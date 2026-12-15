# Najwyżej trzy kolejne liczby dla każdego dużego rzędu

[Wersja ze składem matematycznym (PDF)](Sra_etap100.pdf) · [Źródło (TeX)](Sra_etap100.tex) · [Kod i instrukcja](README.md)

**Etap 100**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Stosujemy kryterium znaków z etapu 81, osłonę z etapu 95 i testy etapu 97 z ich przesłankami. Tutaj $`q=n=r-1,\ m=2n-h`$. Dla danego $`h`$ niech $`P_h`$ oznacza mniejszy z dwóch kresów dolnych z etapu 97. Kładziemy

```math
 \varepsilon=N_\star^{-1/2},\qquad
 H=h_\star+(3A/2-\log X)/D(A).
```

**Wybór progu.** Zaczynamy od $`h=\lfloor H\rfloor`$. Jeżeli $`P_h>\varepsilon`$, zwiększamy $`h`$ do pierwszego wyniku $`P_h\le\varepsilon`$. W przeciwnym razie zmniejszamy $`h`$ aż do $`P_h>\varepsilon`$, po czym wracamy o jeden krok. Oznaczamy otrzymany indeks przez $`k`$. Mamy $`P_{k-1}>\varepsilon,\ P_k\le\varepsilon`$.

**Wynik warunkowy.** Dla wszystkich dostatecznie dużych $`r`$ poszukiwanie trwa ograniczoną liczbę kroków. Przy $`m_c=2n-k`$

```math
 \boxed{m(r)\in\{m_c-1,\ m_c,\ m_c+1\}.}
```

Jeżeli $`P_k<-\varepsilon`$, to $`m(r)=m_c+1`$. Jeśli $`P_{k+1}<-\varepsilon`$, zostają co najwyżej dwie liczby. Nie ma wymogu, by faza była oddalona od zera sumy Gaussa.

**Kolejne rzędy.** W §§11–17 wyprowadzamy przy tych samych założeniach

```math
 0\le m(r+1)-m(r)\le4
```

dla wszystkich dostatecznie dużych $`r`$. W §§8–10 włączamy etap 99 i badamy częstość poszczególnych kroków. Nie znamy efektywnego początku zakresu ani gwarancji rozstrzygania dowolnie bliskich porównań z progiem w arytmetyce skończonej.

## Etap 100. Dane

### 1. Dwie funkcje i ruch poziomu

*Strona 2 w PDF*

Pracujemy na dowolnym ustalonym zakresie $`h=H+O(1)`$, powiększanym w razie potrzeby o dwa sąsiednie poziomy. Przyjmujemy wszystkie parametry etapu 97 z tego samego $`h`$. Używamy skrótów

```math
 \beta=g^2,\quad d_g=\frac{\beta}{(1+\beta)^2},\quad
 U=\tau_0 V,\qquad Y=\tau_0(L_0-2\xi V).
```

Z §§8–11 tamtej pracy

```math
 \begin{aligned}
 R_0(t)&=1+e^{-t}(Y+\kappa tU)+d_g e^{-2t}U^2,\\
 R_1(t)&=1-\beta e^{-t}(Y+(\kappa t+2)U)
                +d_g\beta^2 e^{-2t}U^2 .
 \end{aligned}
```

Tutaj $`t\ge0,\ \beta\sim y_0^2/(4A^2),\ \kappa\to1`$. Przez indeks $`+`$ oznaczamy wielkość z $`h+1`$, przez $`++`$ z $`h+2`$. Indeksu $`q`$ nie zmieniamy, więc $`\tau_0=(-1)^q/(1+\beta)`$ zachowuje znak.

Przy $`M`$ z etapu 97 §4 mamy

```math
 M_+/M\asymp A,\qquad M_{++}/M\asymp A^2 .
```

Wystarcza $`\log M=D_A(h-h_\star)-3A/2+O(1)`$ przez etap 94 C2 z błędem modelu z etapu 97 §2. Wszystkie dane $`g,\zeta,\xi,\kappa,d_\circ`$ oraz ilorazy $`N_{0,+}/N_0`$ zmieniają się względem poprzednich wartości lub 1 o $`O({\cal P}/N_\star^2)`$, gdzie $`{\cal P}`$ oznacza dowolną stałą potęgę $`A`$ razy stałą w osłonie. Wynika to z gładkich modeli etapu 97 §§1–6, pochodnych po $`s`$ w zerze i zmian $`a_0,p,f`$ o $`O({\cal P}/N_\star^2)`$.

### 2. Dlaczego poszukiwanie się kończy

*Strona 3 w PDF*

Przez etap 95 dla pewnego stałego $`C`$

```math
 |\Delta-H|\le C,\qquad \Delta=2r-m(r).
```

Jeżeli $`h\ge H+C+2`$, to $`m=2n-h<m(r)`$. Zatem na takim ustalonym przesunięciu test etapu 97 z $`\delta=1/2`$ nie może dać $`P_h>\varepsilon`$. Nie korzystamy z monotoniczności liczb $`P_h`$.

Z drugiej strony w całym zakresie $`|h-h_\star|\le3A/\ell`$ mamy przez etapy 94 C2, 95 §6 oraz definicje 97 §§1–6

```math
 M\le C'\exp[D_A(h-h_\star)-3A/2],\qquad
 |W|\le {\cal P} X,\quad |W_T|+|b_*|\le{\cal P}.
```

W szczególności przy $`h\le H-B`$ dla ustalonego dostatecznie dużego $`B`$ dostajemy

```math
 |Y|+|U|\le {\cal P} M X\le {\cal P}e^{-B D_A}=o(1).
```

Wykładniki w tych osłonach przed wyborem $`B`$ pochodzą z osłon współczynników i geometrii na całym zakresie, niezależnych od $`B`$. Użyliśmy $`X\ge1/N_\star`$. Wobec ograniczoności $`te^{-t}`$ mamy $`P_h=1+o(1)`$ na tym dolnym końcu. To dowodzi, że $`k=H+O(1)`$.

Pozostaje następująca teza o przejściu między poziomami

```math
 |P_h|\le\varepsilon
 \quad\Longrightarrow\quad
 \min(P_{h+1},P_{h+2})<-\varepsilon .
```

Wykażemy ją przez sprzeczność. Gdyby nie zachodziła, istniałby ciąg $`r\to\infty`$ i badanych $`h`$, na którym wszystkie trzy pary funkcji są co najmniej $`-\varepsilon`$ dla każdego $`t`$, a jedna z funkcji przy $`h`$ osiąga wartość $`o(1)`$. Minimum bliskie zeru jest osiągane, bo obie granice w nieskończoności wynoszą 1.

## Etap 100. Rozdzielenie przypadków

### 3. Z dala od najbliższego zera

*Strona 4 w PDF*

Zapiszmy $`x_\star=\operatorname{dist}(T_\star,\pi/2+\pi\mathbb Z)`$. Najpierw rozpatrzmy podciąg $`x_\star>A^P/N_\star`$ dla dostatecznie dużego stałego $`P`$. W oknie §2 z etapu 94 A i etapu 97 §§1–6 mamy

```math
 |U|+|U_+|\le{\cal P}/(N_\star x_\star)=o(1).
```

W istocie $`M\le{\cal P}/x_\star`$ na tym oknie. Ponadto $`T=T_\star+O({\cal P}/N_\star)`$, również dla $`h+1`$, a $`d_\circ`$ zmienia się o $`O({\cal P}/N_\star^2)`$. Zatem

```math
 |W|\ge A^{-C}x_\star,\qquad
 W_+/W=1+o(1),\qquad |b_*|/N_0=o(|W|).
```

Stosujemy osłony pochodnych etapu 94 A2. Stałą $`P`$ ustalamy po wszystkich tych osłonach. Z §1 i definicji $`L_0,V`$ wynika

```math
 Y_+/Y=(M_+/M)(1+o(1))>0 .
```

Wtedy $`R_0=1+Y e^{-t}+o(1)`$ i $`R_1=1-\beta Y e^{-t}+o(1)`$ jednostajnie w $`t\ge0`$, także na następnym poziomie z jego parametrami. Z hipotetycznego ciągu §2 po przejściu do podciągu zostaje $`Y\to-1`$ albo $`\beta Y\to1`$. W pierwszym przypadku na kolejnym poziomie $`R_0(0)\to-\infty`$, w drugim $`R_1(0)\to-\infty`$, bo $`\beta_+/\beta\to1`$. Obie możliwości są sprzeczne z §2.

Wystarczy rozpatrzyć pozostały zakres $`x_\star\le A^P/N_\star`$. Wszystkie kolejne koszty wielomianowe mogą zależeć od ustalonego $`P`$.

## Etap 100. Blisko zera

### 4. Przesunięcie o jednostkę

*Strona 5 w PDF*

W pozostałym zakresie $`W_T`$ ma stały znak przy ruchu o dwa kroki i $`|W_T|\asymp w_A`$ przez etap 94 B1. Stąd $`U\ne0`$ i

```math
 U_+/U\asymp A,\qquad U_{++}/U\asymp A^2,
```

przy dodatnich ilorazach. Niech $`Z=Y/U`$, tak że w §10 etapu 97 funkcją liniową jest $`Z+\kappa t`$. Mamy

```math
 Z=\frac{-N_0W+b_*}{\zeta W_T}-2\xi,\qquad
 Z_+-Z=-1+o(1).
```

Aby sprawdzić drugą równość, z etapu 94 B2, C1 i $`N_0\sim N_\star`$ bierzemy

```math
 T_+-T=\frac{\pi/(4y_0^{3/2})+o(1)}{N_0}.
```

Pozostałe ruchy z §1, zmiana $`b_*`$ o $`O({\cal P}/N_\star)`$ przez etap 93 D6 i zmiana $`W_T`$ o tyle samo kosztują w $`Z`$ najwyżej $`O({\cal P}/N_\star)`$, ponieważ $`N_0|W|+|W_T|^{-1}\le{\cal P}`$. Także reszta drugiego rzędu w $`W`$ i koszt zmiany tłumienia po pomnożeniu przez $`N_0`$ mają tę osłonę. Zostaje

```math
 -\frac{\pi}{4y_0^{3/2}}\frac{1}{2\sqrt{y_0}/\pi}=-1
```

przez granicę $`\zeta`$ etapu 97 §4. W szczególności $`Z_{++}=Z-2+o(1)`$, a $`(\kappa_{++}-\kappa)t=o(1)`$ dla $`0\le t\le C\log A`$.

W §5 rozważymy ograniczone $`U`$, w §6 podciąg $`|U|\to\infty`$. Każdy hipotetyczny ciąg §2 ma podciąg jednego z tych typów.

### 5. Ograniczony współczynnik

*Strona 6 w PDF*

Gdy $`|U|=O(1)`$, na następnym poziomie $`|U_+|=O(A)`$. Jeśli na poziomie $`h`$ minimum bliskie zera pochodzi z $`R_1`$, to

```math
 R_1(t)=1-\beta Y e^{-t}+o(1)
```

jednostajnie. Zatem $`\beta Y\to1`$. Ponieważ $`Y_+=(U_+/U)[Y-(1+o(1))U]`$, mamy $`\beta_+ Y_+\to+\infty`$. Część kwadratowa $`R_1(0)`$ i składnik z $`2U_+`$ na poziomie $`h+1`$ są $`o(1)`$. Otrzymujemy sprzeczność.

Pozostaje minimum bliskie zera w $`R_0`$. Gdy $`U\ge0`$, z $`R_0(0)\ge-\varepsilon`$ wynika $`Y\ge-1-o(1)`$, a z $`R_0(t)\ge1+\min(Y,0)`$ wynika $`Y\le-1+o(1)`$. Również przy $`U\to0`$ z dowolnej strony mamy $`Y\to-1`$, bo $`\kappa t U e^{-t}=o(1)`$ jednostajnie. W obu przypadkach $`Y_+\to-\infty`$ przez wzór powyżej, a $`d_{g,+}U_+^2=O(1)`$. Zatem następne $`R_0(0)`$ jest ujemne z zapasem.

Po przejściu do podciągu zostaje $`U\le-c<0`$. Wtedy $`Y`$ jest ograniczone. Dolna granica wynika z $`R_0(0)`$, a gdyby $`Y\to+\infty`$, to na każdym stałym odcinku $`R_0`$ byłoby duże, zaś na jego dopełnieniu ujemny wkład $`\kappa t Ue^{-t}`$ można uczynić mniejszym od $`1/2`$ co do modułu. Przy $`t=\log(U_+/U)`$ w następnym $`R_0`$ mamy $`U_+e^{-t}=U`$ oraz $`Z_++\kappa_+t\to+\infty`$. Znowu $`R_0\to-\infty`$.

### 6. Współczynnik rosnący co do modułu

*Strona 7 w PDF*

Niech $`u=|U|\to\infty`$ i $`U_*=(1+\beta)/\beta\asymp A^2`$. Wtedy $`|U_{++}|/U_{*,++}\asymp u`$. Na poziomie $`h+2`$ możemy wybrać

```math
 t_2=\log(|U_{++}|/U_{*,++})=\log u+O(1).
```

Wszystkie rozważane $`t`$ są $`O(\log A)`$ przez osłony etapu 97 §7.

Jeżeli $`U<0`$, to przy $`t_2`$ para funkcji poziomu $`h+2`$ ma argument $`U_{++}e^{-t_2}=-U_{*,++}`$. Podstawienie do §10 etapu 97 z dolną granicą $`-\varepsilon`$ daje

```math
 -3-o(1)\le Z_{++}+\kappa_{++}t_2\le 1+o(1).
```

Po zwiększeniu $`t_2`$ o 10 środkowy wyraz przekracza 2. Jednocześnie z $`R_0\ge-\varepsilon`$ jak tam musiałby być mniejszy od

```math
 (1+\varepsilon)e^{10}/U_{*,++}
                 +d_{g,++}e^{-10}U_{*,++}<1 .
```

To jest niemożliwe.

Gdy $`U>0`$, na pierwotnym poziomie wybieramy $`t_0=\max(0,\log(u/U_*))`$. Wtedy $`u'=u e^{-t_0}\to\infty,\ u'\le U_*`$, więc

```math
 Z+\kappa t_0\ge-(1+\varepsilon)/u'-d_g u'\ge-2 .
```

Ponieważ $`t_2-t_0=\min(\log u,\log U_*)+O(1)\to\infty`$, przez §4 mamy $`Z_{++}+\kappa_{++}t_2\to+\infty`$. Przy dodatnim $`U_{*,++}`$ dokładny wzór §10 etapu 97 daje teraz $`R_1(t_2)\to-\infty`$. To wyklucza ostatni przypadek.

## Etap 100. Wniosek

### 7. Od testu do liczby całkowań

*Strona 8 w PDF*

Otrzymaliśmy implikację §2 dla wszystkich dostatecznie dużych rzędów w dowolnym ustalonym oknie. W szczególności działa ona w oknie, które według §2 obejmuje $`k`$ z procedury wstępnej. Na poziomie $`k-1`$ mamy $`P_{k-1}>\varepsilon`$, a więc $`m(r)\le2n-k+1`$.

Gdy $`P_k<-\varepsilon`$, konieczny znak jest naruszony dla $`m=2n-k`$. Z całkowitości otrzymujemy $`m(r)=2n-k+1`$. W pozostałym przypadku $`|P_k|\le\varepsilon`$, więc jeden z dwóch kolejnych testów daje wynik mniejszy od $`-\varepsilon`$. Tym samym

```math
 m(r)>2n-k-2,\qquad 2n-k-1\le m(r)\le2n-k+1 .
```

Ujemny test już przy $`k+1`$ podnosi dolną granicę do $`2n-k`$. Dowód nie wymaga, by same modelowe minima były monotoniczne w $`h`$. Używamy osobno wystarczającego i koniecznego kierunku kryterium z etapu 81 §1.

**Co pozostaje.** Zawężenie do trzech liczb nie dowodzi, że potrzebne są wszystkie trzy. Dla usunięcia niejednoznaczności trzeba opanować sytuację, kiedy minimum modelowe dotyka zera w granicach błędu. Dotyczy to również możliwego jednoczesnego kontaktu dwóch funkcji w etapie 97 §10. Osobną pracą jest uzyskanie jawnych stałych i oszacowań reszty dla konkretnych rzędów. Cały argument zakłada kontrolę analityczną wcześniejszych etapów, w szczególności rozwinięcie macierzy w etapach 93 i 95.

## Etap 100. Kolejne rzędy

### 8. Wspólna formuła dla pary

*Strona 9 w PDF*

Teraz zakładamy również etap 99. Na $`[R,2R]`$ będziemy pomijać $`O_*(R^{2/3})`$ rzędów, gdzie gwiazdka dopuszcza czynnik będący ustaloną potęgą $`\log R`$. Na pozostałych zachodzi

```math
 \boxed{\displaystyle
 m(r)=2(r-1-j_0)-\lfloor g_0(r-j_0)\rfloor,\qquad
 j_0=\mathbf 1_{\{(-1)^{r-1}\cos T_\star(r)<0\}} .}
```

Wystarcza jedna gałąź $`g_0`$ etapu 98, obliczona na właściwym rzędzie. Zastosujmy oba wycięcia z etapu 99 do $`r`$ i $`r-1`$, wymagając odstępu od liczb całkowitych dla obu gałęzi. Dopuszczamy stałe zwiększenie progu na $`x_\star`$, na przykład do $`2R^{-1/3}`$. Koszt jest nadal $`O_*(R^{2/3})`$ przez §§8–12 tamtej pracy. Przy przesunięciu o jeden można pracować na $`[R,2R]`$ z pominięciem końców.

Ponieważ $`T_\star'=O_*(R^{-1/2})`$, znak kosinusa jest wspólny dla obu punktów, a odległości od zbioru zer są równoważne. Gdy $`j_0=0`$, wzór wynika wprost z etapu 99. Gdy $`j_0=1`$, na rzędzie $`r-1`$ mamy gałąź zerową. Weźmy $`m=m(r-1)=2(n-1)-\lfloor g_0(r-1)\rfloor`$. Wszystkie znaki do rzędu $`r-1`$ są wtedy ścisłe przez dowód z A5 etapu 98 i §1 etapu 99.

Dla $`q=n`$ ten sam poziom daje $`h=2+\lfloor g_0(r-1)\rfloor=H(r)+O(1)`$. Istotnie przez etap 99 §§1–3 zmiana $`h_\star`$ jest $`o(1)`$, a zmiana logarytmu odległości jest $`o(1)`$. Pozostaje sprawdzić jeden znak.

### 9. Przeskok o trzy lub cztery

*Strona 10 w PDF*

Dla brakującego bloku $`q=n`$ w §8 mamy w etapie 97 §8

```math
 R_0(t)=1-\frac{(-1)^n M W_c}{1+g^2}\,e^{-t}+o(1)
```

jednostajnie. To ta sama osłona co w etapie 99 §1. Wymaga jedynie $`h=H(r)+O(1)`$ dla ograniczenia $`M\ll_*1/x_\star`$, a nie odległości od progu $`g_1(r)`$. Wszystkie błędy są $`O_*(1/(x_\star\sqrt R))=o(1)`$. Ponieważ $`(-1)^n W_c<0`$, znak jest ścisły. Dla większych argumentów działa etap 97 §1. Stąd $`m(r)\le m(r-1)`$. Odwrotna nierówność wynika z definicji, co dowodzi §8.

Wzmocnijmy wycięcie, aby §8 zachodził dla $`r`$ i $`r+1`$, z odstępem od zer fazy na wszystkich trzech rzędach. Na odcinku od $`r-1`$ do $`r+1`$ faza nie przechodzi przez zero kosinusa. Zatem $`j_0`$ przełącza się na przeciwną wartość. Jeżeli przy $`r`$ było $`j_0=0`$, mamy

```math
 m(r+1)=m(r).
```

Jeżeli było $`j_0=1`$, mamy

```math
 m(r+1)-m(r)=4-\lfloor g_0(r+1)\rfloor+\lfloor g_0(r-1)\rfloor .
```

Przez etap 99 §4 na całym odcinku

```math
 |g_0'-h_\star'|\ll_*R^{-1/6},\qquad
 h_\star'\sim 2(y_0-1)/(A\ell).
```

Zatem $`0<g_0'<1/2`$ dla dużych $`R`$. Różnica podłóg to 0 albo 1 i uzyskujemy odpowiednio skok o 4 albo 3. Powyższa klasyfikacja wyłącza najwyżej $`O_*(R^{2/3})`$ indeksów w przedziale.

### 10. Częstość trzech rodzajów kroków

*Strona 11 w PDF*

Niech $`R`$ będzie całkowite. Przez $`N_j`$ oznaczmy liczbę $`r`$ w $`[R,2R)`$ z $`m(r+1)-m(r)=j`$. Wtedy

```math
 \boxed{\begin{aligned}
 N_0&=R/2+O_*(R^{2/3}),\\
 N_3&=h_\star(2R)-h_\star(R)+O_*(R^{2/3}),\\
 N_4&=R/2-N_3+O_*(R^{2/3}).
 \end{aligned}}
```

Liczba pozostałych kroków jest $`O_*(R^{2/3})`$. W szczególności

```math
 N_3\sim\frac{2(y_0-1)R}{A(R)\log A(R)}.
```

Istotnie odcinków stałego znaku kosinusa jest $`O_*(\sqrt R)`$ przez etap 94 C3. W każdym parzystości mają liczności różniące się co najwyżej o 1. Po odrzuceniu wyjątków z §9 pozostaje więc $`R/2+O_*(R^{2/3})`$ kroków zerowych i tyle samo łącznie skoków o 3 lub 4. Wyjątki mogą zmienić każdą z tych liczności najwyżej o rząd błędu.

Przez etap 95 wszystkie przyrosty mają rozmiar $`O_*(1)`$, ponieważ $`m(r)=2r-h_\star(r)+O(A/\ell)`$ oraz $`h_\star'=o(1)`$. Sumowanie różnic daje

```math
 \begin{aligned}
 3N_3+4N_4+O_*(R^{2/3})
 &=m(2R)-m(R)\\
 &=2R-h_\star(2R)+h_\star(R)+O_*(1).
 \end{aligned}
```

Wstawiając wzór na $`N_4`$, dostajemy żądaną równość dla $`N_3`$. Równoważność wynika z całkowania jednostajnej osłony $`h_\star'`$ z §9 na $`[R,2R]`$. Zatem odsetek skoków o 3 zanika, choć jest ich więcej niż dopuszczona liczba wyjątków.

## Etap 100. Wszystkie rzędy

### 11. Górna granica każdego przyrostu

*Strona 12 w PDF*

Wykażemy przy tych samych założeniach, że dla wszystkich dostatecznie dużych $`r`$

```math
 \boxed{0\le m(r+1)-m(r)\le4.}
```

Nie wyłączamy żadnego położenia fazy. Dolna granica wynika z definicji. Kładziemy $`q=r-1,\ m=m(r),\ h=2q-m`$. Przez etap 95 mamy $`h=H+O(1)`$. Dla ustalonego przesunięcia obu liczb $`q,m`$ nadal pozostajemy w odpowiednim oknie. Rzeczywiście przez etap 94 C3 zmiana $`T_\star`$ po zmianie rzędu o jeden jest $`O(1/(A N_\star))`$. Wielkość $`X\ge1/N_\star`$ zmienia się więc najwyżej o ograniczony czynnik, a $`h_\star`$ o $`o(1)`$.

Przez etap 97 dla pary $`(q,m)`$ i dla $`(q,m+1)`$ obie funkcje $`R_0,R_1`$ z §1 są co najmniej $`-\varepsilon`$ dla każdego $`t\ge0`$. Inaczej dostalibyśmy dolną granicę na $`m(r)`$ sprzeczną z jego wyborem. Piszemy $`U_*=(1+\beta)/\beta`$ jak w §6. Wykażemy

```math
 |U|\le 2U_*,\qquad |Y|=O(A^2),\qquad
 \max(0,-\beta U)=o(1).
```

Dla $`U\le-U_*`$ mamy sprzeczność z dwoma znakami już na poziomie $`m`$. Wystarczy powtórzyć ujemny przypadek §6 na tym poziomie przy $`t_0=\log(|U|/U_*)`$ i $`t_0+10`$.

### 12. Duży współczynnik dodatni

*Strona 13 w PDF*

Załóżmy $`U\ge2U_*`$. Jesteśmy w zakresie §4, bo poza nim $`|U|=o(1)`$ przez §3. Dla $`t_*=\log(U/U_*)\ge\log2`$ dostajemy z etapu 97 §10

```math
 \begin{aligned}
 R_0(t_*)&=U_*(1+Z+\kappa t_*),\\
 R_1(t_*)&=-(1+\beta)(1+Z+\kappa t_*).
 \end{aligned}
```

Stąd $`Z+\kappa t_*=-1+o(1)`$. Dopuszczamy równoczesne zera, dlatego przechodzimy do pary $`(q,m+1)`$, oznaczonej indeksem $`-`$, bo odpowiada $`h-1`$. Z §4 w odwrotnym kierunku

```math
 U_-/U\asymp 1/A,\qquad
 Z_-=Z+1+o(1),\qquad (\kappa_--\kappa)t_*=o(1)
```

przy dodatnim ilorazie. Tu $`t_*=O(\log A)`$. W punkcie $`t'=t_*-\log 2\ge0`$ zachodzi

```math
 U_-e^{-t'}\asymp A,\qquad
 Z_-+\kappa_- t'=-\log2+o(1).
```

W $`R_{0,-}(t')`$ część liniowa dąży do minus nieskończoności, a kwadratowa jest $`O(1)`$. To przeczy §11.

Zatem $`|U|\le 2U_*`$. Wstawiając $`t=0`$ w oba warunki §11, dostajemy bez dzielenia przez $`U`$

```math
 -1-\varepsilon-d_gU^2\le Y\le
 (1+\varepsilon)/\beta-2U+d_g\beta U^2 .
```

Obie strony są $`O(A^2)`$, co dowodzi drugiej osłony.

### 13. Porównanie z rzędem o jeden niższym

*Strona 14 w PDF*

Gdyby na podciągu $`-\beta U\ge c>0`$, to $`|U|\asymp A^2`$ i z §12 mielibyśmy $`|Z|=|Y/U|=O(1)`$. Przy ustalonym dostatecznie dużym $`t`$ byłoby $`Z+\kappa t>2`$. Tymczasem z $`R_0(t)\ge-\varepsilon`$ przy $`U<0`$

```math
 Z+\kappa t\le (1+\varepsilon)e^t/|U|+d_g|U|e^{-t}<1
```

dla tak wybranego $`t`$ i dużego $`A`$. Dowodzi to ostatniej osłony §11.

Daszek oznacza dane dla $`(q-1,m)`$. Przez $`m\ge m(r-1)`$ mamy $`\widehat R_0(t)\ge-\widehat\varepsilon`$ na całej półosi. Pokażemy

```math
 |\widehat U|+|\widehat Y|=O(1),\qquad
 \max(0,\widehat U)=o(1).
```

W obu parach $`\log M=D_A(h-h_\star)-3A/2+O(1)`$, każdorazowo z lokalnymi danymi. Gdy $`q`$ zmniejszamy o 1, $`h`$ maleje o 2, a zmiana $`h_\star`$ wynosi $`O(1/(A\ell))`$ przez etap 96 B1. Stąd $`\widehat M/M\asymp A^{-2}`$.

Tu i dalej przez $`{\cal P}`$ oznaczamy osłonę z §1. Z etapów 94 C1–C3 i 97 §§2–6 przy obu parach $`T`$ i $`b_*`$ zmieniają się o $`O({\cal P}/N_\star)`$, a $`d_\circ,\zeta,\xi,\beta,\kappa`$ o $`O({\cal P}/N_\star^2)`$. Ponadto $`N_0`$ pozostaje stałe. Porównanie $`Y`$ wymaga zachowania zmiany $`W`$ pierwszego rzędu.

### 14. Przyrosty obu współczynników

*Strona 15 w PDF*

Dla ustalonej zmiany $`(q,m)`$ oznaczmy nowe wielkości indeksem $`1`$ i kładźmy

```math
 c_1=(-1)^{q_1-q}M_1/M,\qquad
 e_1=N_0(T_1-T)/\zeta .
```

Przy oznaczeniach §1 zachodzi

```math
 \begin{aligned}
 U_1&=c_1 U+O({\cal P}/N_\star),\\
 Y_1&=c_1(Y-e_1 U)+O({\cal P}/N_\star).
 \end{aligned}
```

Istotnie $`M\le {\cal P}N_\star`$, $`|c_1|\le{\cal P}`$, a $`N_{0,1}/N_0=1+O({\cal P}/N_\star^2)`$. Pozostałe osłony zmian z końca §13 działają dla każdej ustalonej zmiany indeksów jak w §1. Z etapu 94 A2 mamy

```math
 W_1=W+W_T(T_1-T)+O({\cal P}/N_\star^2),\qquad
 W_{T,1}=W_T+O({\cal P}/N_\star).
```

Podstawiamy do

```math
 U=\tau_0 M\zeta W_T/N_0,\qquad
 Y=\tau_0 M(-W+b_*/N_0)-2\xi U.
```

Iloraz $`\tau_{0,1}/\tau_0`$ ma znak z definicji $`c_1`$ i moduł $`1+O({\cal P}/N_\star^2)`$. Wyraz z $`W_T(T_1-T)`$ daje dokładnie składnik $`-c_1 e_1 U`$ z podaną dokładnością. Nie użyliśmy odwrotności $`W_T`$.

Dla przejścia pod daszek mamy $`e_1=O(1)`$ przez etap 94 B2, C1, bo $`m`$ jest stałe, a $`p`$ zmienia się o $`-2/N_0^2`$. Z $`c_1<0,\ |c_1|\asymp A^{-2}`$ i §11 wynikają obie osłony §13.

### 15. Przejście o cztery całkowania

*Strona 16 w PDF*

Porównamy parę $`(q-1,m)`$ z parą $`(q+1,m+4)`$, oznaczoną tyldą. Mają tę samą różnicę $`h'=2(q-1)-m`$. Używając w §14 jako punktu wyjścia danych z daszkiem otrzymamy, przy $`d=y_0-1`$,

```math
 c_1=1-\delta_1,\qquad
 \delta_1\sim4d/A,\qquad e_1\sim4y_0/A .
```

Zmieniamy rzeczywisty poziom $`v`$ od $`m`$ do $`m+4`$ przy $`h'`$ stałym, z indeksem $`(v+h')/2`$. W modelach piszemy $`a=A_v,\ \nu=v/a,\ p=h'/\nu`$. Mamy

```math
 a'=O(1/v),\quad \nu'/\nu=(1+o(1))/v,\quad p'=O(1/(v\ell)).
```

Przez etap 94 C1 i $`T=\pi\sqrt\nu/(2\sqrt{\rho_c^{\rm mod}(a,p)})`$ pochodna po $`v`$ modelowego punktu minimum z C1 wynosi $`o(1/v)`$, więc $`T'=(1+o(1))T/(2v)`$. Stąd

```math
 \widehat N_0(\widetilde T-\widehat T)
       \sim \frac{\pi}{A\sqrt{y_0}} .
```

Po podzieleniu przez $`\widehat\zeta\to 2\sqrt{y_0}/\pi`$ dostajemy tezę dla $`e_1`$, bo $`y_0^2=\pi^2/8`$.

Do obliczenia $`c_1`$ potrzebujemy pochodnej $`\log M`$ z dokładnością $`o(1/A)`$. Osłona poziomu z błędem $`O(1)`$ nie wystarcza do porównania na tej skali. Użyjemy pełnego wyrażenia modelowego z etapu 98 A2.

### 16. Spadek mnożnika przy stałej różnicy

*Strona 17 w PDF*

Przy $`B_1=h'-H_0(v)`$ mamy przez wzór z etapu 98 A2

```math
 \begin{aligned}
 \log M={}&-\tfrac32 a+D(a)B_1+E_3(1/a,p,1/v)\\
 &\quad+\frac{B_1^2}{\nu}E_4(1/a,p,p_0(a)).
 \end{aligned}
```

W $`E_3`$ zawarliśmy $`\log C_0`$ z etapu 97 §4 oraz stałe. Obie funkcje są gładkie z ograniczonymi pochodnymi, przez niezerową krzywiznę po przeskalowaniu i dodatnią granicę $`C_0`$. Mamy $`B_1=O(A/\ell)`$ na całym odcinku oraz

```math
 B_1'=-H_0'(v)\sim-\frac{d}{A\ell},\qquad D(a)\sim\ell
```

przez etap 81 §12. Pochodne wszystkich wyrazów poza $`D(a)B_1`$ wynoszą $`O({\cal P}/v)`$, również dla wyrazu z $`B_1^2`$ przez czynnik $`1/\nu`$. W iloczynie składnik $`D'(a)a'B_1`$ również jest $`O({\cal P}/v)`$. Zatem

```math
 \frac{d}{dv}\log M=-\frac{d+o(1)}{A}
```

jednostajnie. Po scałkowaniu na odcinku długości 4 i użyciu tej samej parzystości otrzymujemy $`c_1=\widetilde M/\widehat M=1-(4d+o(1))/A`$.

Z §§13–15 mamy teraz

```math
 \widetilde U=(1-\delta_1)\widehat U+O({\cal P}/N_\star),
 \qquad
 \widetilde Y=(1-\delta_1)(\widehat Y-e_1\widehat U)
                 +O({\cal P}/N_\star).
```

W szczególności oba nowe współczynniki są ograniczone.

### 17. Dodatni margines dla obu funkcji

*Strona 18 w PDF*

Porównujemy funkcje przy tej samej wartości $`t\ge0`$. Parametr ten dla każdej pary biegnie niezależnie po całej półosi, więc nie potrzebujemy tu równości argumentów fizycznych $`s`$. Z §1 i §§13–16 mamy jednostajnie

```math
 \begin{aligned}
 \widetilde R_0(t)
 &=\delta_1+(1-\delta_1)\widehat R_0(t)\\
 &\quad -(1-\delta_1)e_1e^{-t}\widehat U+O(A^{-2}).
 \end{aligned}
```

Istotnie w częściach kwadratowych wystarcza $`d_g=O(A^{-2})`$ i ograniczoność obu współczynników przy $`U`$. Koszt zmiany $`\kappa`$ jest najwyżej $`O({\cal P}/N_\star^2)`$ przez $`te^{-t}\le1`$. Z §13 mamy $`\widehat R_0(t)\ge-\widehat\varepsilon`$ i $`\max(0,\widehat U)=o(1)`$. Ponieważ $`e_1>0`$ i $`e_1=O(1/A)`$, dostajemy

```math
 \inf_{t\ge0}\widetilde R_0(t)\ge(4d-o(1))/A .
```

Druga funkcja spełnia $`\widetilde R_1(t)=1+O(A^{-2})`$ jednostajnie przez §1 i ograniczone $`\widetilde U,\widetilde Y`$. Dla dużego $`r`$ obie funkcje przekraczają próg $`\widetilde\varepsilon`$ z dodatnim zapasem. Z etapu 97 przy rzędzie $`r+1`$ dostajemy

```math
 m(r+1)\le m+4=m(r)+4.
```

To kończy dowód §11. Stała $`d>0`$ jest tu niezbędna dla użytej osłony. W rachunku nie wymagaliśmy, by którykolwiek z testów przy faktycznym minimum $`m(r)`$ rozstrzygał znak.
