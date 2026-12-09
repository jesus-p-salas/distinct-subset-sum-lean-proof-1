using System;
using System.Collections.Generic;
using System.Numerics;

namespace AlteaForwardTail;

// The physical parity split, complement anchors and three/four item factors
// used by the factored exact control. Exact keys retain witnesses, so a hit
// does not need to rebuild a second set of half tables.
public sealed class PreparedFactoredMitm
{
    public sealed class Counts
    {
        public readonly PackedFiberSearch.Work Work=new();
        public long Setup,RightRecords,Probes,OffsetRecords,RecoveryWork;
    }

    private readonly record struct Entry(long Sum,ulong Mask);
    private readonly record struct Offset(long Sum,ulong Mask,bool Reflected);
    private readonly record struct Witnesses(ulong First,ulong Last);
    private readonly Dictionary<long,Witnesses> index=new();
    private readonly Entry[] leftPrefixes,leftTail;
    private readonly ulong full;
    private readonly long total;
    public Counts Metrics { get; }=new();
    private PackedFiberSearch.Work Work=>Metrics.Work;

    public PreparedFactoredMitm(long[] physicalWeights)
    {
        if(physicalWeights.Length>36) throw new ArgumentOutOfRangeException(nameof(physicalWeights));
        List<Entry> left=[],right=[];
        long rightTotal=0;
        ulong rightMask=0;
        full=(1UL<<physicalWeights.Length)-1;
        Work.Arithmetic+=2;
        for(int i=0;i<physicalWeights.Length;i++)
        {
            long weight=physicalWeights[i];
            if(weight<0) throw new ArgumentOutOfRangeException(nameof(physicalWeights));
            ulong bit=1UL<<(physicalWeights.Length-i-1);
            total=checked(total+weight);
            Work.Reads++;Work.Arithmetic+=4;Work.Tests+=3;
            if((i&1)==0)
            {
                if(i!=0) {left.Add(new(weight,bit));Work.Writes++;}
            }
            else
            {
                rightTotal+=weight;
                rightMask|=bit;
                Work.Arithmetic+=2;
                if(i!=1) {right.Add(new(weight,bit));Work.Writes++;}
            }
        }
        int leftCut=Math.Max(0,left.Count-3),rightCut=Math.Max(0,right.Count-4);
        Work.Arithmetic+=2;Work.Tests+=2;
        leftPrefixes=Sums(left,0,leftCut);
        leftTail=Sums(left,leftCut,left.Count);
        var rightPrefixes=Sums(right,0,rightCut);
        var rightTail=Sums(right,rightCut,right.Count);
        foreach(var prefix in rightPrefixes)
        {
            Work.Reads++;
            foreach(var suffix in rightTail)
            {
                long sum=prefix.Sum+suffix.Sum;
                ulong mask=prefix.Mask|suffix.Mask;
                Work.Reads++;Work.Arithmetic+=4;
                Add(sum,mask);
                Add(rightTotal-sum,rightMask^mask);
            }
        }
        Metrics.RightRecords=index.Count;
        Metrics.Setup=Work.Total;
    }

    public ulong? Find(long target,bool finishCoverage=false)
    {
        Work.Tests+=3;
        if(target<0 || target>total) return null;
        if(target==0) return 0;
        long reflected=total-target;
        Work.Arithmetic++;
        var offsets=new List<Offset>(2*leftTail.Length);
        HashSet<long>? seen=finishCoverage?null:new();
        Work.Arithmetic++;Work.Tests++;
        foreach(var item in leftTail)
        {
            Work.Reads++;Work.Arithmetic+=2;
            Include(target-item.Sum,item.Mask,false);
            Include(reflected-item.Sum,item.Mask,true);
        }
        ulong? best=null;
        foreach(var prefix in leftPrefixes)
        {
            Work.Reads++;
            foreach(var offset in offsets)
            {
                long need=offset.Sum-prefix.Sum;
                Metrics.Probes++;
                Work.Reads++;Work.Arithmetic++;Work.IndexOps++;Work.Tests++;
                if(!index.TryGetValue(need,out var right)) continue;
                long start=Work.Total;
                ulong mask=prefix.Mask|offset.Mask|(offset.Reflected?right.Last:right.First);
                Work.Arithmetic+=2;Work.Tests+=2;
                if(offset.Reflected){mask^=full;Work.Arithmetic++;}
                if(best.HasValue) best=Choose(best.Value,mask,first:true);
                else best=mask;
                Metrics.RecoveryWork+=Work.Total-start;
                if(!finishCoverage) return best;
            }
        }
        return best;

        void Include(long sum,ulong mask,bool flip)
        {
            Work.Tests++;
            if(seen!=null)
            {
                Work.IndexOps++;Work.Tests++;
                if(!seen.Add(sum)) return;
                Work.Writes++;
            }
            offsets.Add(new(sum,mask,flip));
            Metrics.OffsetRecords++;
            Work.Writes++;
        }
    }

    private void Add(long sum,ulong mask)
    {
        Work.IndexOps++;Work.Tests++;Work.Writes++;
        if(index.TryAdd(sum,new(mask,mask))) return;
        var old=index[sum];
        index[sum]=new(Choose(old.First,mask,first:true),Choose(old.Last,mask,first:false));
        Work.IndexOps+=2;Work.Writes++;
    }

    private ulong Choose(ulong old,ulong candidate,bool first)
    {
        int byRank=BitOperations.PopCount(candidate).CompareTo(BitOperations.PopCount(old));
        Work.Arithmetic+=2;Work.Tests+=3;
        int order=byRank==0?candidate.CompareTo(old):byRank;
        return (first?order<0:order>0)?candidate:old;
    }

    private Entry[] Sums(List<Entry> items,int first,int end)
    {
        var sums=new Entry[1<<(end-first)];
        Work.Writes+=sums.Length;Work.Arithmetic+=2;
        for(int i=first,size=1;i<end;i++,size*=2)
        {
            var item=items[i];
            Work.Reads++;Work.Arithmetic++;
            for(int j=0;j<size;j++)
            {
                var e=sums[j];
                sums[size+j]=new(e.Sum+item.Sum,e.Mask|item.Mask);
                Work.Reads++;Work.Arithmetic+=3;Work.Writes++;
            }
        }
        return sums;
    }
}
