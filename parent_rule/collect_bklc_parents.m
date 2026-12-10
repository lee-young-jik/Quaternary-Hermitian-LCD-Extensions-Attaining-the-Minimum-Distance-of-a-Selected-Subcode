// 'parent_length' is supplied by the SSH client.
SetColumns(0);
F<w> := GF(4);
alphabet := [F!0, F!1, w, w^2];
n := parent_length;
for k in [4..n] do
    try
        C, found := BestKnownLinearCode(F, n, k);
        if not found then
            printf "MISSING %o %o\n", n, k;
        else
            G := GeneratorMatrix(C);
            assert Nrows(G) eq k and Ncols(G) eq n;
            adjoint := Matrix(F, n, k, &cat[[G[j,i]^2 : j in [1..k]] : i in [1..n]]);
            printf "PARENT %o %o %o\n", n, k, k-Rank(G*adjoint);
            for row in Rows(G) do
                printf "ROW %o\n", Join([IntegerToString(Index(alphabet, x)-1) : x in Eltseq(row)], "");
            end for;
        end if;
    catch e
        printf "FAILED %o %o\n", n, k;
    end try;
end for;
print "DONE", n;
quit;
