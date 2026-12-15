# Etap 69. Stała graniczna deficytu Sry

[PDF, 21 stron](Sra_etap69.pdf) · [Pełny tekst](Sra_etap69.md) · [Źródło XeLaTeX](Sra_etap69.tex) · [Testy dokładne](check69.py) · [Próba numeryczna](spectrum69.py)

**Projekt dowodu warunkowego.** Dla $S(t)=\Phi(\sqrt t)$ niech $m_{\rm Sra}(r)$ będzie najmniejszą liczbą całkowań od $t$ do nieskończoności zapewniającą wymagany znak wszystkich minorów do rzędu $r$ włącznie (§1). Przy dwóch wejściowych oszacowaniach, H+ w §3 oraz (2) w §1, otrzymujemy

$$
\lim_{r\to\infty}
\frac{(2r-m_{\rm Sra}(r))\log r\,\log\log r}{r}=\sqrt2\,\pi-4.
$$

Oznacza to oszczędność około $0{,}442883\,r/(\log r\,\log\log r)$ całkowań względem $2r$ w granicy dużych rzędów. Nie znamy progu ani błędu dla ustalonego $r$. Argument nie zakłada hipotezy Riemanna i nie daje jej dowodu. Praca wymaga niezależnej recenzji. Nie ma formalizacji w Lean.

## Co sprawdzić w pierwszej kolejności

| Wynik | Gdzie sprawdzić zależności |
|---|---|
| Dodatnia masa widmowa na dowolnym przedziale powyżej $2\eta b$ | §§13–16, w szczególności (19). Ten rachunek dotyczy samego szeregu theta. |
| Wykluczenie równoczesnych znaków w obszarze (3) | §§5–12 i 17. Wymaga H+ na każdym ustalonym odcinku. §4 podaje przejście z [części III etapu 65](../upper-bound/Sra_dowod.pdf), w szczególności z oszacowania pochodnej po przeniesieniu błędu w III §16. |
| Wyznaczenie dokładnej stałej | §18. Po dodaniu nierówności dla rzędów $r$ i $r-k$ potrzebna jest pełna [dolna granica z etapu 66, wzór (1)](../audit-66/Sra_etap66.pdf). Sam przykład ze współczynnikiem $0{,}44$ nie wystarcza. |

## Uzupełnienie do §6 etapu 68

W [poprzednim tekście](../deficit-68/Sra_etap68.pdf) krok dla ilorazu $P_j/R_j$ używa znaku $R_j(L-1)$ na brzegu, gdzie przeprowadzona indukcja go nie dostarczała. Paragrafy 6–7 niniejszego suplementu prowadzą indukcję dla $H=h+1$, a iloraz szacują w mniejszym obszarze dla $h$. W oryginalnym prostokącie można równoważnie użyć o jedną pochodną mniej w argumentach asymptotycznych. Pliki etapu 68 pozostawiono w pierwotnej wersji, by można było porównać obie argumentacje.

## Powtórzenie testów

Skrypty są samodzielne. W katalogu niniejszego suplementu, z użyciem Pythona 3.12 i bez opcji optymalizacji, można wykonać poniższe polecenia.

~~~sh
sha256sum -c SHA256SUMS
python3 -m pip install sympy==1.14.0 python-flint==0.9.0 numpy==2.3.5 scipy==1.17.0
python3 check69.py
python3 spectrum69.py
~~~

- [checks69.log](checks69.log) obejmuje rachunek symboliczny, sprawdzenie argumentów indeksowych w 278 502 punktach, tożsamości na ułamkach i wartość stałej w arytmetyce przedziałowej. Te kontrole nie weryfikują jednostajności oszacowań H+ ani (2).
- [spectrum69.log](spectrum69.log) porównuje dwie siatki ze wzorem (19) dla siedmiu wartości parametru $\nu$. Ostatnia kolumna to stosunek wyniku na gęstszej siatce do przewidywanej granicy. Obliczenia zmiennoprzecinkowe mogą się różnić na ostatnich cyfrach między platformami. Parametr $\nu$ nie jest rzędem wyznacznika.

Aby odtworzyć skład PDF z pliku TeX, należy uruchomić dwukrotnie polecenie **xelatex Sra_etap69.tex** w katalogu roboczym z kopiami źródeł. Użyte fonty to Lato i Liberation Serif. [SHA256SUMS](SHA256SUMS) opisuje pliki opublikowane w tym katalogu.
