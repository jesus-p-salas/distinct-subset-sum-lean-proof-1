using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Runtime.InteropServices;

namespace AlteaForwardTail;

public static class PackedFiberSearch
{
    private readonly record struct Entry(long Sum, ulong Mask);
    private sealed record Bits(ulong[] Words, bool Full = false);
    private readonly record struct ModularEntry(int Residue, int Request);
    public sealed record Rung(int Modulus, long In, long Out, int A, int B, long LeftRecords,
        long RightRecords, long JoinChecks, long Work);

    public sealed class Work
    {
        public long Visits, Reads, Writes, Arithmetic, Tests, IndexOps;
        public long Rotations, WordVisits, WordReads, WordWrites, AllocatedWords, DagEntries, ForcedFiber;
        public long Candidates, Targets, PairPlans, CompatiblePlans, PairChecks, ExactProbes;
        public long Filter, Extract, Verify, Divisions;
        public long Refine;
        public List<Rung>? Rungs;
        public long OutsideChoices, QuotientTargets;
        public long JoinLeftRecords, JoinRightRecords;
        public int ResidualItems, Modulus;
        public int SplitA, SplitB;
        public long Divisor, NextDivisor;
        public string Branch = "";
        public long Total => Visits + Reads + Writes + Arithmetic + Tests + IndexOps;
    }

    // q initial indices are the correction block. The rest form K.
    public static (ulong? Mask, Work Counts) Find(IReadOnlyList<long> weights, int q, long target,
        int modulus, bool batch, bool unbalanced = false, IReadOnlyList<int>? ladder = null)
    {
        if (q < 0 || q > weights.Count || modulus < 64 || modulus > (1 << 23) ||
            (modulus & (modulus - 1)) != 0) throw new ArgumentOutOfRangeException();
        var work = new Work { Modulus = modulus, ResidualItems = weights.Count - q, Branch = "fiber" };
        var input = Prepare(weights, work, out long total);
        if (target < 0 || target > total) return (null, work);
        int low = modulus - 1, words = modulus >> 6;
        var residual = Allocate();
        residual[0] = 1;
        work.WordWrites++;
        work.Writes++;
        var support = new Bits(residual);
        long residualTotal = 0;
        for (int i = q; i < input.Length; i++)
        {
            work.Reads++;
            work.Arithmetic++;
            residualTotal += input[i].Sum;
            support = Rotate(support, (int)(input[i].Sum & low), includeSource: true);
            work.Arithmetic++;
        }
        // Complement symmetry makes t-R a translate of R.
        var rows = new Bits[q + 1];
        work.Writes += rows.Length;
        work.Arithmetic += 2;
        rows[q] = Rotate(support, (int)((target - residualTotal) & low), includeSource: false);
        for (int i = q - 1; i >= 0; i--)
        {
            work.Reads += 2;
            work.Writes++;
            work.Arithmetic += 2;
            rows[i] = Rotate(rows[i + 1], (int)(-input[i].Sum & low), includeSource: true);
        }
        work.Filter = work.Total;
        work.ForcedFiber = rows[q].Full ? 1 : 0;
        return Collect(input, q, target, modulus, batch, work, (i, r) => Has(rows[i], r), unbalanced, ladder);
        bool Has(Bits b, int residue)
        {
            work.Reads++;
            work.WordReads++;
            work.Arithmetic += 3;
            work.Tests++;
            return (b.Words[residue >> 6] & (1UL << (residue & 63))) != 0;
        }
        ulong[] Allocate()
        {
            work.AllocatedWords += words;
            work.Writes += words;
            work.WordWrites += words;
            return new ulong[words];
        }
        Bits Rotate(Bits src, int shift, bool includeSource)
        {
            work.Tests += 2;
            if (shift == 0 || src.Full) return src;
            var dst = Allocate();
            ulong aggregate = ulong.MaxValue;
            int bump = shift >> 6, bits = shift & 63, wordMask = words - 1;
            work.Rotations++;
            work.Arithmetic += 3;
            for (int i = 0; i < words; i++)
            {
                int from = (i - bump) & wordMask;
                ulong value = src.Words[from] << bits;
                work.WordVisits++;
                work.WordReads++;
                work.Reads++;
                work.Arithmetic += 3;
                work.Tests += 2;
                if (bits != 0)
                {
                    value |= src.Words[(from - 1) & wordMask] >> (64 - bits);
                    work.WordReads++;
                    work.Reads++;
                    work.Arithmetic += 5;
                }
                if (includeSource)
                {
                    value |= src.Words[i];
                    work.WordReads++;
                    work.Reads++;
                    work.Arithmetic++;
                }
                aggregate &= dst[i] = value;
                work.Arithmetic++;
                work.WordWrites++;
                work.Writes++;
            }
            return new(dst, aggregate == ulong.MaxValue);
        }
    }

    public static (ulong? Mask, Work Counts) FindSparse(IReadOnlyList<long> weights, int q, long target,
        int modulus, bool batch, int horizon, bool unbalanced = false, IReadOnlyList<int>? ladder = null,
        bool indexedLadder = false)
    {
        if (q < 0 || q > weights.Count || horizon < 0 || modulus < 64 || modulus > (1 << 23) ||
            (modulus & (modulus - 1)) != 0) throw new ArgumentOutOfRangeException();
        var work = new Work { Modulus = modulus, ResidualItems = weights.Count - q, Branch = "sparse-fiber" };
        var input = Prepare(weights, work, out long total);
        if (target < 0 || target > total) return (null, work);
        int low = modulus - 1, wordMask = (modulus >> 6) - 1;
        var support = new Dictionary<int, ulong> { [0] = 1 };
        work.IndexOps++;
        work.Writes++;
        long residualTotal = 0;
        for (int i = q; i < input.Length; i++)
        {
            work.Reads++;
            work.Arithmetic += 2;
            residualTotal += input[i].Sum;
            support = Rotate(support, (int)(input[i].Sum & low), includeSource: true);
        }
        int count = Math.Min(q, horizon), first = q - count;
        var rows = new Dictionary<int, ulong>[count + 1];
        work.Writes += rows.Length;
        work.Arithmetic += 2;
        rows[count] = Rotate(support, (int)((target - residualTotal) & low), includeSource: false);
        for (int i = q - 1; i >= first; i--)
        {
            work.Reads += 2;
            work.Writes++;
            work.Arithmetic += 2;
            rows[i - first] = Rotate(rows[i - first + 1], (int)(-input[i].Sum & low), includeSource: true);
        }
        work.Filter = work.Total;
        return Collect(input, q, target, modulus, batch, work, Has, unbalanced, ladder, indexedLadder);

        bool Has(int i, int residue)
        {
            work.Tests++;
            if (i < first) return true;
            work.Reads++;
            work.Arithmetic += 2;
            work.IndexOps++;
            if (!rows[i - first].TryGetValue(residue >> 6, out ulong bits)) return false;
            work.WordReads++;
            work.Arithmetic += 3;
            work.Tests++;
            return (bits & (1UL << (residue & 63))) != 0;
        }
        Dictionary<int, ulong> Rotate(Dictionary<int, ulong> src, int shift, bool includeSource)
        {
            work.Tests++;
            if (shift == 0) return src;
            int wordShift = shift >> 6, bits = shift & 63;
            work.Arithmetic += 2;
            work.Rotations++;
            var dst = new Dictionary<int, ulong>();
            foreach (var (word, value) in src)
            {
                work.WordVisits++;
                work.WordReads++;
                work.Reads++;
                work.Tests++;
                if (includeSource) Set(word, value);
                int to = (word + wordShift) & wordMask;
                work.Arithmetic += 3;
                Set(to, value << bits);
                work.Tests++;
                if (bits != 0)
                {
                    work.Arithmetic += 4;
                    Set((to + 1) & wordMask, value >> (64 - bits));
                }
            }
            work.AllocatedWords += dst.Count;
            return dst;

            void Set(int key, ulong data)
            {
                work.Tests++;
                if (data == 0) return;
                ref ulong cell = ref CollectionsMarshal.GetValueRefOrAddDefault(dst, key, out bool present);
                work.IndexOps++;
                if (present) { work.Reads++; work.WordReads++; }
                cell |= data;
                work.Arithmetic++;
                work.Writes++;
                work.WordWrites++;
            }
        }
    }

    private static (ulong? Mask, Work Counts) Collect(Entry[] input, int q, long target, int modulus,
        bool batch, Work work, Func<int, int, bool> has, bool unbalanced, IReadOnlyList<int>? ladder,
        bool indexedLadder = false)
    {
        var targets = new Dictionary<long, ulong>();
        if (has(0, 0)) Visit(0, 0, 0, 0);
        work.Extract = work.Total - work.Filter;
        return Finish(input[q..], targets, modulus, batch, unbalanced, ladder, work, indexedLadder);

        void Visit(int i, int residue, long sum, ulong mask)
        {
            work.Visits++;
            work.DagEntries++;
            if (i == q)
            {
                work.Candidates++;
                AddTarget(targets, target - sum, mask, work);
                work.Arithmetic++;
                return;
            }
            work.Reads++;
            if (has(i + 1, residue)) Visit(i + 1, residue, sum, mask);
            var item = input[i];
            int extended = (int)((residue + item.Sum) & (modulus - 1));
            work.Arithmetic += 2;
            if (has(i + 1, extended))
            {
                work.Arithmetic += 2;
                Visit(i + 1, extended, sum + item.Sum, mask | item.Mask);
            }
        }
    }

    // Enumerate the two projections once. This is a small-input control for
    // the support builder, including the cost of visiting all correction masks.
    public static (ulong? Mask, Work Counts) FindEnumerated(IReadOnlyList<long> weights, int q, long target,
        int modulus, bool unbalanced, IReadOnlyList<int>? ladder = null)
    {
        if (q < 0 || q > weights.Count || q > 30 || modulus < 64 || (modulus & (modulus - 1)) != 0)
            throw new ArgumentOutOfRangeException();
        var work = new Work { Modulus = modulus, ResidualItems = weights.Count - q, Branch = "enumerated-support" };
        var input = Prepare(weights, work, out long total);
        if (target < 0 || target > total) return (null, work);
        int low = modulus - 1;
        int[] increments = input.Skip(q).Select(item => (int)(item.Sum & low)).Where(r => r != 0).ToArray();
        work.Reads += weights.Count - q;
        work.Arithmetic += weights.Count - q;
        work.Tests += weights.Count - q;
        work.Writes += increments.Length;
        int[] residues = new int[checked((int)(1L << increments.Length))];
        work.Writes += residues.Length;
        int used = 1;
        foreach (int r in increments)
        {
            work.Reads++;
            for (int i = 0; i < used; i++)
            {
                work.Reads++;
                work.Arithmetic += 2;
                work.Writes++;
                residues[used + i] = (residues[i] + r) & low;
            }
            used *= 2;
        }
        var support = new ulong[modulus >> 6];
        work.Writes += support.Length;
        work.WordWrites += support.Length;
        work.AllocatedWords += support.Length;
        foreach (int residue in residues)
        {
            work.Reads += 2;
            work.Writes++;
            work.Arithmetic += 4;
            work.WordReads++;
            work.WordWrites++;
            support[residue >> 6] |= 1UL << (residue & 63);
        }
        work.Filter = work.Total;
        var targets = new Dictionary<long, ulong>();
        long sum = 0;
        ulong mask = 0;
        for (int step = 0; step < (1 << q); step++)
        {
            if (step != 0)
            {
                var item = input[BitOperations.TrailingZeroCount((uint)step)];
                work.Reads++;
                work.Arithmetic += 4;
                work.Tests++;
                sum += (mask & item.Mask) == 0 ? item.Sum : -item.Sum;
                mask ^= item.Mask;
            }
            work.DagEntries++;
            work.Visits++;
            work.Arithmetic += 2;
            work.Reads++;
            work.Tests++;
            long need = target - sum;
            int residue = (int)(need & low);
            work.Arithmetic += 3;
            work.WordReads++;
            if ((support[residue >> 6] & (1UL << (residue & 63))) == 0) continue;
            work.Candidates++;
            AddTarget(targets, need, mask, work);
        }
        work.Extract = work.Total - work.Filter;
        return Finish(input[q..], targets, modulus, batch: true, unbalanced, ladder, work);
    }

    private static (ulong?, Work) Finish(Entry[] residual, Dictionary<long, ulong> targets,
        int modulus, bool batch, bool unbalanced, IReadOnlyList<int>? ladder, Work work, bool indexedLadder = false)
    {
        if (ladder != null)
        {
            work.Rungs = new();
            int previous = modulus;
            foreach (int next in ladder)
            {
                if (next <= previous || (next & (next - 1)) != 0 || next > (1 << 30))
                    throw new ArgumentException("Rungs must be increasing powers of two.", nameof(ladder));
                if (targets.Count == 0) break;
                targets = indexedLadder ? RefineByMembership(residual, targets, next, work) :
                    RefineTargets(residual, targets, next, work);
                previous = next;
            }
            work.Refine = work.Total - work.Filter - work.Extract;
        }
        work.Targets = targets.Count;
        var result = unbalanced || ladder != null ? VerifyUnbalanced(residual, targets, work) :
            Verify(residual, targets, modulus, batch, work);
        work.Verify = work.Total - work.Filter - work.Extract - work.Refine;
        return (result, work);
    }

    private static Dictionary<long, ulong> RefineByMembership(Entry[] input, Dictionary<long, ulong> targets,
        int modulus, Work w)
    {
        long before = w.Total;
        int count = targets.Count, k = input.Length, low = modulus - 1;
        // Keep B a proper subset of a nonempty K. Clamping zero to one
        // costs only a constant factor and avoids building all of R_M(K).
        int a = Math.Max(k == 0 ? 0 : 1, JoinSplit(k, count, w));
        int[] shifts = Residues(0, a);
        int[] right = Residues(a, k);
        ulong[]? occupied = null;
        int words = modulus >> 6;
        // Bound bitmap initialization by the size of the indexed list.
        // A word budget of four per key still gives linear setup.
        if (words <= 4L * right.Length)
        {
            occupied = new ulong[words];
            w.Writes += words;
            w.WordWrites += words;
            w.AllocatedWords += words;
            foreach (int value in right)
            {
                occupied[value >> 6] |= 1UL << (value & 63);
                w.Reads += 2;
                w.Arithmetic += 4;
                w.Writes++;
                w.WordReads++;
                w.WordWrites++;
            }
        }
        else right = MergeSort(right, (x, y) => x <= y, w);
        var survivors = new Dictionary<long, ulong>();
        long probes = 0;
        foreach (var request in targets)
        {
            int need = (int)(request.Key & low);
            w.Reads++;
            w.Arithmetic++;
            foreach (int shift in shifts)
            {
                int value = (need - shift) & low;
                probes++;
                w.Reads++;
                w.Arithmetic += 2;
                if (!Contains(value)) continue;
                AddTarget(survivors, request.Key, request.Value, w);
                break;
            }
        }
        w.Rungs!.Add(new(modulus, count, survivors.Count, a, k - a, probes, right.Length, probes, w.Total - before));
        return survivors;

        bool Contains(int value)
        {
            if (occupied != null)
            {
                w.Reads++;
                w.WordReads++;
                w.Arithmetic += 3;
                w.Tests++;
                return (occupied[value >> 6] & (1UL << (value & 63))) != 0;
            }
            int lo = 0, hi = right.Length;
            while (lo < hi)
            {
                int mid = (lo + hi) >> 1;
                int key = right[mid];
                w.Arithmetic++;
                w.Reads++;
                w.Tests++;
                if (key == value) return true;
                w.Tests++;
                if (key < value) lo = mid + 1; else hi = mid;
            }
            return false;
        }
        int[] Residues(int start, int end)
        {
            var increments = new List<int>();
            for (int i = start; i < end; i++)
            {
                w.Reads++;
                w.Arithmetic++;
                w.Tests++;
                int shift = (int)(input[i].Sum & low);
                if (shift == 0) continue;
                increments.Add(shift);
                w.Writes++;
            }
            var residues = new int[checked((int)(1L << increments.Count))];
            w.Writes += residues.Length;
            int len = 1;
            foreach (int shift in increments)
            {
                w.Reads++;
                for (int i = 0; i < len; i++)
                {
                    residues[len + i] = (residues[i] + shift) & low;
                    w.Reads++;
                    w.Arithmetic += 2;
                    w.Writes++;
                }
                len *= 2;
            }
            return residues;
        }
    }

    private static Dictionary<long, ulong> RefineTargets(Entry[] input, Dictionary<long, ulong> targets,
        int modulus, Work w)
    {
        long before = w.Total, checks = 0;
        int count = targets.Count, k = input.Length, a = Math.Max(k == 0 ? 0 : 1, JoinSplit(k, count, w)), low = modulus - 1;
        var original = targets.ToArray();
        var request = new ModularEntry[count];
        var keep = new bool[count];
        w.Reads += count;
        w.Writes += 3L * count;
        for (int i = 0; i < count; i++)
        {
            request[i] = new((int)(original[i].Key & low), i);
            w.Reads++;
            w.Arithmetic++;
            w.Writes++;
        }
        request = MergeSort(request, (x, y) => x.Residue <= y.Residue, w);
        ModularEntry[] left = Grow(request, 0, a, subtract: true, distinct: false);
        ModularEntry[] right = Grow([default], a, k, subtract: false, distinct: true);
        var survivors = new Dictionary<long, ulong>();
        int r = 0;
        foreach (var x in left)
        {
            w.Reads++;
            while (r < right.Length)
            {
                w.Reads++;
                w.Tests++;
                checks++;
                if (right[r].Residue >= x.Residue) break;
                r++;
            }
            if (r == right.Length) break;
            w.Reads += 2;
            w.Tests += 2;
            checks++;
            if (right[r].Residue != x.Residue || keep[x.Request]) continue;
            keep[x.Request] = true;
            w.Writes++;
            var found = original[x.Request];
            w.Reads++;
            AddTarget(survivors, found.Key, found.Value, w);
        }
        w.Rungs!.Add(new(modulus, count, survivors.Count, a, k - a, left.Length, right.Length, checks, w.Total - before));
        return survivors;

        ModularEntry[] Grow(ModularEntry[] seed, int first, int end, bool subtract, bool distinct)
        {
            if (!subtract) w.Writes++; // Zero-residue seed.
            var values = seed;
            for (int item = first; item < end; item++)
            {
                w.Reads++;
                long value = input[item].Sum;
                int shift = (int)((subtract ? -value : value) & low);
                w.Arithmetic += 2;
                if (shift == 0 && distinct) continue;
                // The shifted copy stays sorted after rotating its wrap point.
                int cut = modulus - shift, lo = 0, hi = values.Length;
                w.Arithmetic++;
                while (lo < hi)
                {
                    int mid = (lo + hi) >> 1;
                    w.Arithmetic++;
                    w.Reads++;
                    w.Tests++;
                    if (values[mid].Residue < cut) lo = mid + 1; else hi = mid;
                }
                int wrap = lo, i = 0, j = 0, pos = 0;
                var next = new ModularEntry[checked(2 * values.Length)];
                w.Writes += next.Length;
                var shifted = Shift();
                while (i < values.Length && j < values.Length)
                {
                    w.Reads++;
                    w.Tests++;
                    if (values[i].Residue <= shifted.Residue) Write(values[i++]);
                    else { Write(shifted); if (++j < values.Length) shifted = Shift(); }
                }
                while (i < values.Length) { Write(values[i++]); w.Reads++; }
                while (j < values.Length) { Write(shifted); if (++j < values.Length) shifted = Shift(); }
                if (pos != next.Length)
                {
                    Array.Resize(ref next, pos);
                    w.Reads += pos;
                    w.Writes += 2L * pos;
                }
                values = next;

                ModularEntry Shift()
                {
                    int offset = j + wrap;
                    w.Arithmetic += 3;
                    w.Reads++;
                    w.Tests++;
                    if (offset >= values.Length) offset -= values.Length;
                    var entry = values[offset];
                    return entry with { Residue = (entry.Residue + shift) & low };
                }
                void Write(ModularEntry entry)
                {
                    if (distinct && pos != 0)
                    {
                        w.Reads++;
                        w.Tests++;
                        if (next[pos - 1].Residue == entry.Residue) return;
                    }
                    next[pos++] = entry;
                    w.Writes++;
                }
            }
            return values;
        }
    }

    public static (ulong? Mask, Work Counts) FindExact(IReadOnlyList<long> weights, long target, bool unbalanced = false)
    {
        var work = new Work { Branch = "exact", ResidualItems = weights.Count };
        var input = Prepare(weights, work, out long total);
        if (target < 0 || target > total) return (null, work);
        var targets = new Dictionary<long, ulong>();
        AddTarget(targets, target, 0, work);
        work.Targets = 1;
        work.Filter = work.Total;
        var result = unbalanced ? VerifyUnbalanced(input, targets, work) :
            Verify(input, targets, 64, batch: false, work);
        work.Verify = work.Total - work.Filter;
        return (result, work);
    }

    // Verified quotient: all items but a short exception block share a divisor.
    // Every exception with the required residue supplies one exact quotient target.
    public static (ulong? Mask, Work Counts) DivideOrExact(IReadOnlyList<long> weights, long target,
        int scale, bool batch)
    {
        var work = new Work { Modulus = scale, Branch = "exact" };
        var input = Prepare(weights, work, out long total);
        if (target < 0 || target > total) return (null, work);
        long g = Gcd(input, work);
        if (g <= 1) g = scale;
        var core = new List<Entry>();
        var exceptions = new List<Entry>();
        foreach (var entry in input)
        {
            work.Reads++;
            work.Arithmetic++;
            work.Tests++;
            if (entry.Sum % g == 0)
                core.Add(entry);
            else
                exceptions.Add(entry);
            work.Writes++;
        }
        var targets = new Dictionary<long, ulong>();
        IReadOnlyList<Entry> residual = input;
        if (exceptions.Count <= 8 && core.Count > exceptions.Count)
        {
            work.Divisor = g;
            work.Branch = exceptions.Count == 0 ? "global-division" : "block-division";
            for (int i = 0; i < core.Count; i++)
            {
                var item = core[i];
                work.Reads++;
                work.Arithmetic++;
                work.Divisions++;
                core[i] = item with { Sum = item.Sum / g };
                work.Writes++;
            }
            residual = core;
            foreach (var e in Build(exceptions, work))
            {
                work.Reads++;
                work.Arithmetic += 2;
                work.Tests++;
                work.OutsideChoices++;
                long difference = target - e.Sum;
                if (difference < 0 || difference % g != 0) continue;
                work.Arithmetic++;
                work.Divisions++;
                AddTarget(targets, difference / g, e.Mask, work);
            }
            work.QuotientTargets = targets.Count;
            if (exceptions.Count > 0 && targets.Count > 0 && Gcd(core, work) is > 1 and var next)
            {
                work.NextDivisor = next;
                var reduced = new Dictionary<long, ulong>();
                foreach (var request in targets)
                {
                    work.Reads++;
                    work.Arithmetic++;
                    work.Tests++;
                    if (request.Key % next != 0) continue;
                    work.Arithmetic++;
                    work.Divisions++;
                    AddTarget(reduced, request.Key / next, request.Value, work);
                }
                targets = reduced;
                if (targets.Count > 0)
                    for (int i = 0; i < core.Count; i++)
                    {
                        var item = core[i];
                        work.Reads++;
                        work.Arithmetic++;
                        work.Divisions++;
                        core[i] = item with { Sum = item.Sum / next };
                        work.Writes++;
                    }
            }
        }
        else AddTarget(targets, target, 0, work);
        work.ResidualItems = residual.Count;
        work.Targets = targets.Count;
        work.Filter = work.Total;
        var result = Verify(residual, targets, scale, batch, work);
        work.Verify = work.Total - work.Filter;
        return (result, work);
    }

    private static long Gcd(IEnumerable<Entry> entries, Work work)
    {
        long g = 0;
        foreach (var e in entries)
        {
            work.Reads++;
            work.Tests++;
            if (g == 1) break;
            long b = e.Sum;
            while (b != 0)
            {
                work.Arithmetic++;
                (g, b) = (b, g % b);
            }
        }
        return g;
    }

    private static Entry[] Prepare(IReadOnlyList<long> weights, Work work, out long total)
    {
        if (weights.Count > 64) throw new ArgumentOutOfRangeException(nameof(weights));
        var result = new Entry[weights.Count];
        work.Writes += result.Length;
        total = 0;
        for (int i = 0; i < weights.Count; i++)
        {
            long weight = weights[i];
            if (weight < 0) throw new ArgumentOutOfRangeException(nameof(weights));
            total = checked(total + weight);
            result[i] = new(weight, 1UL << (weights.Count - 1 - i));
            work.Visits++;
            work.Arithmetic += 3;
            work.Writes++;
        }
        return result;
    }

    private static void AddTarget(Dictionary<long, ulong> targets, long key, ulong mask, Work w)
    {
        w.IndexOps++;
        if (targets.TryAdd(key, mask)) w.Writes++;
    }

    private static Entry[] Build(IEnumerable<Entry> items, Work w, Entry[]? initial = null, int sign = 1)
    {
        Entry[] list = initial ?? [default];
        if (initial == null) w.Writes++;
        foreach (var e in items)
        {
            w.Reads++;
            var output = new Entry[checked(2 * list.Length)];
            w.Writes += output.Length;
            int i = 0, j = 0, n = 0;
            var shifted = Shift();
            while (i < list.Length && j < list.Length)
            {
                w.Reads++;
                w.Tests++;
                if (list[i].Sum <= shifted.Sum) output[n++] = list[i++];
                else { output[n++] = shifted; if (++j < list.Length) shifted = Shift(); }
            }
            while (i < list.Length) { output[n++] = list[i++]; w.Reads++; }
            while (j < list.Length) { output[n++] = shifted; if (++j < list.Length) shifted = Shift(); }
            w.Writes += output.Length;
            list = output;

            Entry Shift()
            {
                var a = list[j];
                w.Reads++;
                w.Arithmetic += 2;
                return new(sign > 0 ? a.Sum + e.Sum : a.Sum - e.Sum, a.Mask | e.Mask);
            }
        }
        return list;
    }

    private static ulong? VerifyUnbalanced(IReadOnlyList<Entry> residual, Dictionary<long, ulong> targets, Work w)
    {
        if (targets.Count == 0) return null;
        int k = residual.Count;
        int a = JoinSplit(k, targets.Count, w);
        w.SplitA = a;
        w.SplitB = k - a;
        var request = new Entry[targets.Count];
        w.Writes += request.Length;
        int pos = 0;
        foreach (var (sum, mask) in targets)
        {
            request[pos++] = new(sum, mask);
            w.Reads++;
            w.Writes++;
        }
        request = MergeSort(request, (x, y) => x.Sum <= y.Sum, w);
        Entry[] left = Build(residual.Take(a), w, request, sign: -1);
        Entry[] right = Build(residual.Skip(a), w);
        w.JoinLeftRecords = left.Length;
        w.JoinRightRecords = right.Length;
        int l = 0, r = 0;
        while (l < left.Length && r < right.Length)
        {
            var x = left[l];
            var y = right[r];
            w.PairChecks++;
            w.Reads += 2;
            w.Tests++;
            if (x.Sum == y.Sum) return x.Mask | y.Mask;
            w.Tests++;
            if (x.Sum < y.Sum) l++; else r++;
        }
        return null;
    }

    private static int JoinSplit(int k, int count, Work w)
    {
        int a = 0;
        // Moving one item from B to A improves c*2^a+2^(k-a)
        // exactly while c < 2^(k-2a-1).
        for (int power = k - 1; power >= 0; power -= 2)
        {
            w.Arithmetic++;
            w.Tests++;
            if ((ulong)count >= (1UL << power)) break;
            a++;
        }
        return a;
    }

    private static T[] MergeSort<T>(T[] values, Func<T, T, bool> first, Work w)
    {
        if (values.Length <= 1) return values;
        var temp = new T[values.Length];
        w.Writes += temp.Length;
        for (int width = 1; width < values.Length; width *= 2)
        {
            for (int start = 0; start < values.Length; start += 2 * width)
            {
                int mid = Math.Min(start + width, values.Length);
                int end = Math.Min(mid + width, values.Length);
                int i = start, j = mid, dest = start;
                w.Arithmetic += 4;
                while (i < mid && j < end)
                {
                    var x = values[i];
                    var y = values[j];
                    w.Reads += 2;
                    w.Tests++;
                    if (first(x, y)) { temp[dest++] = x; i++; }
                    else { temp[dest++] = y; j++; }
                }
                while (i < mid) { temp[dest++] = values[i++]; w.Reads++; }
                while (j < end) { temp[dest++] = values[j++]; w.Reads++; }
                w.Writes += end - start;
            }
            (values, temp) = (temp, values);
        }
        return values;
    }

    private static ulong? Verify(IReadOnlyList<Entry> k, Dictionary<long, ulong> targets, int modulus, bool batch, Work w)
    {
        if (targets.Count == 0) return null;
        var left = Build(k.Where((_, i) => (i & 1) == 0), w);
        var right = Build(k.Where((_, i) => (i & 1) != 0), w);
        if (!batch || targets.Count <= 1)
        {
            foreach (var q in targets)
            {
                w.Reads++;
                if (Scan(left, right, q.Key, q.Value) is ulong hit) return hit;
            }
            return null;
        }
        int low = modulus - 1;
        var leftBins = Bucket(left, e => e.Sum);
        var rightBins = Bucket(right, e => e.Sum);
        var requestBins = Bucket(targets, e => e.Key);
        if (leftBins.Count > rightBins.Count) (leftBins, rightBins) = (rightBins, leftBins);
        foreach (var query in requestBins)
        foreach (var a in leftBins)
        {
            w.PairPlans++;
            w.Reads += 2;
            w.Arithmetic += 2;
            w.IndexOps++;
            if (!rightBins.TryGetValue((query.Key - a.Key) & low, out var b)) continue;
            w.CompatiblePlans++;
            w.Tests++;
            if ((long)a.Value.Count * b.Count <= (long)query.Value.Count * (a.Value.Count + b.Count))
            {
                foreach (var x in a.Value)
                foreach (var y in b)
                {
                    w.PairChecks++;
                    w.Reads += 2;
                    w.Arithmetic++;
                    w.IndexOps++;
                    w.ExactProbes++;
                    if (targets.TryGetValue(x.Sum + y.Sum, out ulong qMask)) return qMask | x.Mask | y.Mask;
                }
            }
            else
            {
                foreach (var q in query.Value)
                {
                    w.Reads++;
                    if (Scan(a.Value, b, q.Key, q.Value) is ulong hit) return hit;
                }
            }
        }
        return null;

        Dictionary<int, List<T>> Bucket<T>(IEnumerable<T> source, Func<T, long> key)
        {
            var bins = new Dictionary<int, List<T>>();
            foreach (T entry in source)
            {
                w.Reads++;
                w.Arithmetic++;
                int residue = (int)(key(entry) & low);
                w.IndexOps++;
                if (!bins.TryGetValue(residue, out var bucket))
                {
                    bins[residue] = bucket = new();
                    w.IndexOps++;
                    w.Writes++;
                }
                bucket.Add(entry);
                w.Writes++;
            }
            return bins;
        }
        ulong? Scan(IReadOnlyList<Entry> a, IReadOnlyList<Entry> b, long target, ulong qMask)
        {
            int i = 0, j = b.Count - 1;
            while (i < a.Count && j >= 0)
            {
                var x = a[i];
                var y = b[j];
                long sum = x.Sum + y.Sum;
                w.PairChecks++;
                w.Reads += 2;
                w.Arithmetic++;
                w.Tests++;
                if (sum == target) return qMask | x.Mask | y.Mask;
                w.Tests++;
                if (sum < target) i++; else j--;
            }
            return null;
        }
    }
}
