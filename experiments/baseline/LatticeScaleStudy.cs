using System.Text.Json;
using AlteaForwardTail;

internal static partial class GroupCoordinateStudy
{
    private sealed record LatticeScaleInput(int Bits,int Rep,long[] Weights,LatticeScaleQuery[] Queries,
        int[]? PairedOrder,int PairedSetupVisits);
    private sealed record LatticeScaleQuery(long Target,ulong? Mask);

    public static void RunLatticeScaleBaseline(string path,bool paired=false,bool decisionOnly=false)
    {
        Console.WriteLine("bits\tn\trep\ttarget\tmask\tsetup\tsearch\tprobes\trightRecords");
        var options=new JsonSerializerOptions { PropertyNameCaseInsensitive=true };
        foreach(string line in File.ReadLines(path))
        {
            var input=JsonSerializer.Deserialize<LatticeScaleInput>(line,options)!;
            int n=input.Weights.Length;
            int[] order=paired
                ? input.PairedOrder??throw new InvalidOperationException("Missing paired input order.")
                : Enumerable.Range(0,n).OrderBy(i=>i%2==0).ToArray();
            if(order.Length!=n || !order.Order().SequenceEqual(Enumerable.Range(0,n)))
                throw new InvalidOperationException("Input order must be a permutation.");
            var physical=new long[n];
            for(int i=0;i<n;i++) physical[order[i]]=input.Weights[i];
            var baseline=new PreparedFactoredMitm(physical);
            var metrics=baseline.Metrics;
            foreach(var query in input.Queries)
            {
                long before=metrics.Work.Total, probes=metrics.Probes;
                var raw=baseline.Find(query.Target);
                ulong? mask=null;
                if(raw.HasValue)
                {
                    ulong mapped=0;
                    foreach(int i in order) mapped=(mapped<<1)|((raw.Value>>(n-i-1))&1);
                    mask=mapped;
                }
                bool matches=decisionOnly?mask.HasValue==query.Mask.HasValue:mask==query.Mask;
                if(decisionOnly && mask.HasValue)
                {
                    long sum=0;
                    for(int i=0;i<n;i++)
                        if(((mask.Value>>(n-i-1))&1)!=0) sum+=input.Weights[i];
                    matches&=sum==query.Target;
                }
                if(!matches)
                    throw new InvalidOperationException($"Scale fixture mismatch for {input.Bits}/{n}/{input.Rep}/{query.Target}.");
                long setup=metrics.Setup+(paired?input.PairedSetupVisits:0);
                Console.WriteLine(string.Join("\t",input.Bits,n,input.Rep,query.Target,mask,setup,
                    metrics.Work.Total-before,metrics.Probes-probes,metrics.RightRecords));
            }
        }
    }
}
