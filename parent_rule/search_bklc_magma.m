// 'parents' contains [n, k, digit rows] from the frozen BKLC export.
SetColumns(0);
F<w> := GF(4);
alphabet := [F!0, F!1, w, w^2];

function HermitianGram(G)
    return G * Matrix(F, Ncols(G), Nrows(G),
        &cat[[G[j,i]^2 : j in [1..Nrows(G)]] : i in [1..Ncols(G)]]);
end function;

function GetDistance(C)
    if Dimension(C) le 8 then
        try
            return MinimumWeight(C : MaximumTime := 0.25);
        catch e
            return 0;
        end try;
    end if;
    // In echelon coordinates an information vector of support >= 3
    // cannot yield weight below 3. Unit and pair combinations suffice
    // for an exact answer when one yields weight at most 3.
    G := EchelonForm(GeneratorMatrix(C));
    D := Dimension(C);
    pivots := [Min([j : j in [1..Ncols(G)] | G[i,j] ne 0]) : i in [1..D]];
    pivot_block := Matrix(F, D, D, &cat[[G[i,j] : j in pivots] : i in [1..D]]);
    if pivot_block ne IdentityMatrix(F, D) then
        G := pivot_block^-1*G;
    end if;
    words := Rows(G);
    best := Minimum([Weight(v) : v in words]);
    if best le 2 then return best; end if;
    for i in [1..#words-1] do
        for j in [i+1..#words] do
            for a in [F!1,w,w^2] do
                distance := Weight(words[i]+a*words[j]);
                if distance eq 2 then return 2; end if;
                best := Min(best,distance);
            end for;
        end for;
    end for;
    return best le 3 select best else 0;
end function;

function TakeColumns(V, J)
    return Matrix(F, Nrows(V), #J, &cat[[V[i,j] : j in J] : i in [1..Nrows(V)]]);
end function;

directions := [v : v in VectorSpace(F, 3) | not IsZero(v) and
    v[Min([i : i in [1..3] | v[i] ne 0])] eq 1];
assert #directions eq 21;

for parent in parents do
    n, k := Explode(parent[1]);
    G := Matrix(F, k, n, [alphabet[i+1] : i in parent[2]]);
    gram := HermitianGram(G);
    H := BasisMatrix(Nullspace(gram));
    h := Nrows(H);
    if h gt 3 then
        printf "RESULT %o %o hull_too_large\n", n, k;
        continue;
    end if;
    d := GetDistance(LinearCode(G));
    if d eq 0 then
        printf "RESULT %o %o parent_distance_pending\n", n, k;
        continue;
    end if;

    status := "no_gain_in_tested_quotients";
    found := false;
    for choice in [1..8] do
        if choice le 4 then
            a := [1,2,4,5][choice];
            V := Matrix(F, [Eltseq(directions[((a*i + choice) mod 21)+1]) : i in [0..k-1]]);
        else
            J := Sort(SetToSequence({((choice*j + j*j) mod n)+1 : j in [0..2]}));
            if #J ne 3 then continue; end if;
            V := TakeColumns(G, J);
        end if;
        if Rank(V) ne 3 or Rank(H*V) ne h then
            continue;
        end if;
        B := BasisMatrix(Nullspace(V));
        assert Nrows(B) eq k-3;
        dB := GetDistance(LinearCode(B*G));
        if dB eq 0 then
            status := "protected_distance_pending";
            continue;
        end if;
        if dB le d then
            continue;
        end if;

        J := [];
        for j in [1..3] do
            if Rank(TakeColumns(H*V, Append(J,j))) gt #J then
                Append(~J,j);
            end if;
        end for;
        assert #J eq h;
        S := TakeColumns(V,J);
        for i in [1..((dB-d+1) div 2)] do
            S := HorizontalJoin(S, HorizontalJoin(V,V));
        end for;
        E := HorizontalJoin(G,S);
        assert Rank(HermitianGram(E)) eq k and Rank(S) eq 3;
        assert IsZero(B*S);
        // B retains its weight. Every other word gains at least two per pair.
        printf "RESULT %o %o verified_extension %o %o %o %o\n", n, k, d, dB, Ncols(E), choice;
        for row in Rows(S) do
            printf "SUFFIX %o\n", Join([IntegerToString(Index(alphabet,x)-1) : x in Eltseq(row)], "");
        end for;
        found := true;
        break;
    end for;
    if not found then
        printf "RESULT %o %o %o %o\n", n, k, status, d;
    end if;
end for;
print "DONE";
quit;
