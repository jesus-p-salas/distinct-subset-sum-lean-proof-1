if (args.Length != 1)
{
    Console.Error.WriteLine("Usage: Baseline <path-to-fixture.jsonl>");
    return 2;
}

GroupCoordinateStudy.RunLatticeScaleBaseline(args[0]);
return 0;
