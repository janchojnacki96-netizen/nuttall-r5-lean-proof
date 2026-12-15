# Dwa testy skalarne dla dowolnej fazy

[Wersja ze składem matematycznym (PDF)](Sra_etap97.pdf) · [Źródło (TeX)](Sra_etap97.tex) · [Kod i instrukcja](README.md)

**Etap 97**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`n=r-1,\ 2n=\pi A e^{2A},\ \ell=\log A`$. Z etapu 95 bierzemy $`h_\star,D(A),X,N_\star`$ i kładziemy

```math
 H=h_\star+\frac{3A/2-\log X}{D(A)}.
```

Dla każdego ustalonego $`B>0`$ rozpatrujemy całkowite $`h`$ z $`|h-H|\le B`$ i poziom $`m=2n-h`$. Dla dostatecznie dużego stałego $`B`$ obejmuje to właściwy poziom i jego sąsiadów. Dopuszczamy wszystkie odległości od zera sumy Gaussa, także zero.

**Test przy przesłankach §1.** Z modelu liczymy $`g,L_0,L_1,V,\gamma`$. Dla $`j=0,1`$ badamy dwie funkcje z §8 postaci

```math
 R_j(t)=1+(\alpha_j+\beta_j t)e^{-t}+\eta_j e^{-2t},
 \qquad t\ge0 .
```

Niech $`R_{\min}`$ będzie mniejszym z obu kresów dolnych. Dla dowolnego ustalonego $`0<\delta<1`$ i wszystkich dostatecznie dużych $`r`$

```math
 \begin{aligned}
 R_{\min}>N_\star^{-1+\delta}&\ \Longrightarrow\ m(r)\le m,\\
 R_{\min}<-N_\star^{-1+\delta}&\ \Longrightarrow\ m(r)>m .
 \end{aligned}
```

W pasie pomiędzy tymi progami test może nie rozstrzygać. Granice są asymptotyczne. Nie podajemy efektywnego początku zakresu $`r`$. Nie potrzeba dokładnej zatrzymanej macierzy nawet w zerze.

## Etap 97. Model

### 1. Dane używane w obliczeniu

*Strona 2 w PDF*

Przyjmujemy przesłanki i wnioski analityczne etapów 93–95 oraz kryterium znaków etapu 81 §1. Nie potrzebujemy założenia o oddaleniu fazy od zer. Stosujemy oznaczenia

```math
 \begin{aligned}
 q&=n,\quad f=q/m,\qquad m=\pi a e^L,\quad16s=L^2-2La,\\
 \alpha&=a/L,\quad \nu=m/a=N^2,\quad p=h/\nu,\quad
 a_0=a(0),\quad N_0=N(0).
 \end{aligned}
```

Symbolem $`{\cal P}`$ oznaczamy osłonę $`O(A^C)`$ z dowolnym ustalonym wykładnikiem. Może on zależeć od $`B`$. Mamy $`N_0\sim N_\star`$, $`\log N_\star=A+O(1)`$. Pracujemy na $`0\le \nu s\le a^2`$. Dla większych $`s`$ etap 95 §§8–9 daje ścisłe znaki również na naszym zakresie $`h`$, gdyż

```math
 h\le h_\star+5A/(2D(A))+O(1)<H_0(m)+3A_m/D(A).
```

Przy argumentach $`1/a,\alpha`$ definiujemy z etapu 93 A3 i A5

```math
 \begin{aligned}
 P^{\rm mod}&={\cal N}(f)+\frac{11L/4+{\cal N}_1(f)}m,\\
 C^{\rm mod}(z)&={\cal C}(f,z)+{\cal C}_1(f,z)/m .
 \end{aligned}
```

Pierwsze wyrażenie zastępuje $`(\log P_q)/m`$, drugie $`(\log\chi_q(z))/m`$. Błąd każdego wynosi $`O(a/m^2)`$, z ustaloną liczbą pochodnych po $`z`$ na mniejszym dysku dla drugiego. Nie różniczkujemy tych błędów po $`s`$.

### 2. Szybka faza i jej pochodna

*Strona 3 w PDF*

Niech $`P=\pi/2,\ \beta=\pi/8,\ y_0=\pi/\sqrt8`$. Używamy modelu z etapu 94 C1 ze zmienionym brzegiem etapu 95 §3

```math
 \begin{aligned}
 \phi(s,R)&=P^{\rm mod}+\frac pa\log(R/a)
      +\frac{8\alpha(\beta^2+s)}{aR}-2C^{\rm mod}(R/a),\\
 \rho(s)&=\arg\min_{[1/100,4]}\phi(s,R),\qquad
 \sigma(s)=\phi(s,\rho(s))-1/m,\\
 T(s)&=\pi N\sqrt{\alpha/(2\rho(s))}.
 \end{aligned}
```

Parametry $`m,q`$ pozostają stałe przy różniczkowaniu po $`s`$. Kładziemy

```math
 \gamma=a_0\sigma'(0),\qquad \omega=T'(0)/N_0,\qquad
 u=N_0^2s,\qquad t=\gamma u .
```

W tych definicjach stosujemy tylko funkcje modelowe. Krzywizna $`a\phi_{RR}`$ ma jednostajną dodatnią dolną granicę. Z §1 i etapu 94 C1 moduły różnic $`\rho,\sigma,T`$ od dokładnych odpowiedników w etapie 95 są odpowiednio ograniczone przez

```math
 {\cal P}/N_0^4,\qquad {\cal P}/N_0^4,\qquad {\cal P}/N_0^3 .
```

Dla położenia stosujemy różnicę pochodnych po $`R`$, dla wartości minimum wystarcza norma supremum. Stąd błąd w $`m\sigma`$ jest najwyżej $`{\cal P}/N_0^2`$.

Pochodne do drugiego rzędu po $`s`$ funkcji modelowych $`\rho,\sigma,T/N_0`$ są ograniczone przez $`{\cal P}`$. Wynika to z analityczności etapu 93 A, równań z §1 i niezerowej krzywizny. Logarytm $`\log a`$ mieści się w tej osłonie.

### 3. Zależność od argumentu w małym przedziale

*Strona 4 w PDF*

Jednostajnie dla $`u=O(A^2)`$ na odcinku z §1

```math
 \begin{aligned}
 m\sigma(s)&=m\sigma(0)+\gamma u+O({\cal P}/N_0^2),\\
 T(s)&=T(0)+\omega u/N_0+O({\cal P}/N_0^3).
 \end{aligned}
```

To wzór Taylora z §2 przy $`m=a_0 N_0^2`$. Takie same osłony pozostają, gdy po lewej stronie wstawimy dane dokładne.

Mamy

```math
 \gamma\longrightarrow4/y_0,\qquad
 \omega\longrightarrow-\pi/y_0^{5/2}.
```

Istotnie $`a'=O(1/a),\ (1/a)'=O(a^{-3}),\ \alpha'=O(a^{-2}),\ N'/N=O(a^{-2})`$ z równań §1. W pochodnej po $`s`$ funkcji $`a\phi`$ przy stałym $`R`$ jedyny wyraz niezanikający to $`8\alpha/R\to4/R`$. Dla $`a{\cal N}(f)`$ używamy ograniczonych pochodnych po $`1/a,\alpha`$, z mnożnikiem $`a`$. Dla $`aC^{\rm mod}(R/a)`$ stosujemy znikanie w zerze argumentu, co usuwa pozorną osobliwość. Te osłony trwają po pochodnej po $`R`$.

W minimum $`\rho(0)\to y_0,\ a_0\phi_{RR}(0,\rho(0))\to1/y_0`$ przez etap 81 §6. Różniczkowanie warunku minimum daje $`\rho'(0)\to4/y_0`$. Dla wartości minimum wyraz z $`\rho'`$ znika. Różnica pomiędzy pochodną $`a\sigma`$ i $`a\sigma'`$ to $`a'\sigma=o(1)`$. Dostajemy obie granice. Zatem $`t`$ jest dodatnią wielokrotnością $`u`$ dla dużych $`r`$.

### 4. Dane w zerze i iloraz wielomianów

*Strona 5 w PDF*

Wszystkie symbole na tej stronie liczymy przy $`s=0`$ z modelu §2. Piszemy $`\rho=\rho(0),\ T=T(0),\ k=\phi_{RR}(0,\rho)`$. Z etapu 93 D8 bierzemy

```math
 \begin{aligned}
 d_\circ&=\frac{y_0^2}{a_0\rho^3 k}-1,\qquad
 C_0=\frac{P^{3/2}\sqrt{1+d_\circ}}{\sqrt2\,e\rho^2},\\
 M&=C_0 N_0^4 e^{-m\sigma(0)},\qquad
 W=W(T,d_\circ),\quad W_T=\partial_T W(T,d_\circ).
 \end{aligned}
```

Współczynnik $`b_*`$ wyznaczamy z etapu 93 D6. W definicjach B1–B4, D1–D6 wstawiamy modele §1 w miejsca obu logarytmów dzielonych przez $`m`$. Używamy tej samej gałęzi pierwiastków i $`T`$ z §2. Poprawka $`b_*`$ może być istotna nawet przy małym $`W`$.

Niech $`R_f(z)`$ będzie rozwiązaniem bliskim 1 równania etapu 93 A4

```math
 R_f=1-z{\cal D}(f)+z^2{\cal B}(f)/R_f .
```

Definiujemy przy $`R`$ bliskim $`\rho`$

```math
 \begin{aligned}
 g(R)&=\sqrt{{\cal B}(f)}\,\frac{R/a_0}{R_f(R/a_0)},\qquad g=g(\rho),\\
 \zeta&=\frac{2(1+d_\circ)\rho^{3/2}}\pi\,\frac{g'(\rho)}{g(\rho)} .
 \end{aligned}
```

Mamy $`g\sim y_0/(2A)>0,\ \zeta\to 2\sqrt{y_0}/\pi`$, bo $`{\cal B}(f)\to1/4,\ g'(\rho)/g(\rho)=1/\rho+O(1/a_0)`$.

## Etap 97. Wektory

### 5. Zastąpienie wektorów ciągiem geometrycznym

*Strona 6 w PDF*

Niech $`w_i=g^i,\ z_i=i g^i,\ 0\le i\le q`$. Indeks $`i`$ odpowiada stopniowi $`q-i`$. Dla dokładnych wektorów etapu 93 B3 i D5 w rozszerzeniu z etapu 95 mamy

```math
 \|b(s)-w\|_1\le{\cal P}/N_0^2,\qquad
 \|v(s)-\zeta W_T z\|_1\le{\cal P}/N_0 .
```

W zerze dowodzimy pierwszej osłony dla funkcji $`\mathfrak b_i(R)`$ z D8 w porównaniu z $`g(R)^i`$. Dla $`i\le q/2`$ dokładna funkcja jest iloczynem po $`l=q-i,\ldots,q-1`$ czynników

```math
 \sqrt{B_{l+1}}\,(R/a_0)\,\chi_l(R/a_0)/\chi_{l+1}(R/a_0).
```

Przez etap 93 A3–A4 każdy czynnik jest ograniczony przez $`C/a_0`$, a od $`g(R)`$ różni się o najwyżej $`C(i+1)/(a_0m)`$. Na tym zakresie $`{\cal B}`$ jest oddalona od zera. Rozpisanie różnicy iloczynów daje osłonę $`(C/a_0)^i(i+1)^2/m`$. Dla $`i>q/2`$ wystarcza sam zanik geometryczny przez B3. Na stałym zespolonym otoczeniu mamy te same osłony, więc także po różniczkowaniu po $`R`$ na mniejszym otoczeniu.

Sumujemy osłony i wstawiamy $`\rho`$, z błędem położenia z §2. Z D8 wynika w zerze druga osłona, bo $`(g(R)^i)'=i g(R)^i g'(R)/g(R)`$. Przejście do dodatniego $`s`$ uzasadniamy w §6.

### 6. Jednostajność i pięć współczynników

*Strona 7 w PDF*

Dla dodatniego $`s`$ stosujemy dowód §5 przy właściwych $`a,\alpha`$. Zmiana $`g(R)`$, również po pochodnej, wynosi $`O({\cal P}/N_0^2)`$ przez §§1–3. To samo zachodzi po złożeniu z $`R=at/r_0`$ etapu 93 B2, gdzie w tej jednej formule $`t=e^x-1`$, oraz po pochodnych po $`y,\psi`$ w kontakcie. Istotnie przez etap 94 C2 i §2 siodło i miejsce kontaktu są wyznaczone przez równania o pochodnych oddalonych od zera. W ich współczynnikach przyrosty wynoszą $`O({\cal P}/N_0^2)`$. Dotyczy to również $`C_0,d_\circ`$ z definicji D5 w rozszerzeniu etapu 95.

Zatem zmiana w $`b,b_y,b_\psi`$ jest $`O_1({\cal P}/N_0^2)`$. W $`v`$ z D5 dochodzi zmiana $`W_T`$ rzędu $`O({\cal P}/N_0)`$ przez §3 i etap 94 A2. Kończy to dowód §5 bez stosowania wzoru D8 przy dodatnim $`s`$. Podobnie $`b_*(s)=b_*+O({\cal P}/N_0)`$ przez etap 93 D6.

Poza $`g,\gamma`$ kładziemy

```math
 \begin{aligned}
 L_0&=M(-W+b_*/N_0),\\
 V&=(M/N_0)\zeta W_T,\qquad
 L_1=-(M/N_0)(\omega/\gamma)W_T=\kappa V,\\
 \kappa&=-\omega/(\gamma\zeta)\longrightarrow1 .
 \end{aligned}
```

Ostatnia granica wynika z §§3–4 i $`y_0^2=\pi^2/8`$. Definicja $`\kappa`$ pozostaje poprawna, gdy $`V=0`$.

## Etap 97. Macierz

### 7. Osłona nawet przy dużym mnożniku

*Strona 8 w PDF*

W normie sumy modułów wpisów otrzymujemy jednostajnie

```math
 \boxed{\begin{aligned}
 \delta M(s)&=e^{-t}\big[(L_0+L_1 t)ww^t+
                     V(wz^t+zw^t)\big]+E(s),\\
 \|E(s)\|_1&\le{\cal P}/N_0 .
 \end{aligned}}
```

Indeks górny $`t`$ przy wektorze oznacza transpozycję. Najpierw zauważmy, że z etapu 94 C2 i §2

```math
 M\le {\cal P}/X\le{\cal P}N_0,\qquad M|W|\le {\cal P}.
```

Druga osłona wynika z etapu 95 §6, czyli $`|T-T_\star|\le{\cal P}/N_\star`$, oraz znikania $`W`$ na zbiorze zer przy każdym tłumieniu. Zatem wszystkie trzy liczby $`L_0,L_1,V`$ są ograniczone przez $`{\cal P}`$.

Z §§2–3, 6 dla danych dokładnych w małym przedziale

```math
 \begin{aligned}
 M_0(s)&=Me^{-t}(1+O({\cal P}/N_0^2)),\\
 W(T_{\rm dok}(s),d_{\circ,{\rm dok}}(s))
 &=W+(\omega/\gamma)t W_T/N_0+O({\cal P}/N_0^2).
 \end{aligned}
```

W drugim wzorze używamy etapu 94 A2 do drugich pochodnych. W szczególności błąd bezwzględny $`W`$ po pomnożeniu przez $`M`$ wynosi co najwyżej $`{\cal P}/N_0`$. Stosujemy dwa wyrazy etapu 93 z rozszerzeniem etapu 95 §6, osłony wektorów z §§5–6 i $`N/N_0=1+O({\cal P}/N_0^2)`$. Reszta etapu 93 pomnożona przez $`M_0(s)`$ również wystarcza do tezy. Nie dzielimy błędu przez $`W`$.

## Etap 97. Wyznacznik

### 8. Wszystkie bloki i jedna formuła

*Strona 9 w PDF*

Niech $`S=\operatorname{diag}((-1)^{q-i})_{0\le i\le q}`$. Przez indeks $`j`$ przy macierzy oznaczamy pozostawienie wierszy i kolumn od $`j`$ do $`q`$. Jest to blok do stopnia $`q-j`$. Kładziemy

```math
 \begin{aligned}
 \tau_j&=\frac{(-1)^{q-j}g^{2j}}{1+g^2},\qquad
 \xi=\frac{g^2}{1+g^2},\qquad d_g=\frac{g^2}{(1+g^2)^2},\\
 R_j(t)&=1+\tau_j e^{-t}\big[L_0+L_1t+2V(j-\xi)\big]
                 +d_g \tau_j^2 V^2 e^{-2t}.
 \end{aligned}
```

Dla każdego $`0\le j\le q`$ mamy

```math
 \frac{\det(S_j+\delta M_j(s))}{\det S_j}
       = R_j(t)+O({\cal P}/N_0).
```

Znak lewej strony jest znakiem $`F_{q-j+1}`$ przez zmianę bazy etapu 94 C2.

Najpierw włączamy $`E_j`$ z §7 do macierzy bazowej. Jej odwrotność wynosi $`S_j+O({\cal P}/N_0)`$ w normie operatorowej. Iloraz wyznaczników bazowych wynosi $`1+O({\cal P}/N_0)`$, gdyż

```math
 |\det(I+S_j E_j)-1|\le \exp(\|E_j\|_1)-1 .
```

Istotnie rozwijamy po minorach głównych i stosujemy osłonę każdego przez iloczyn sum modułów w jego wierszach. Brak tu czynnika od wymiaru. Teraz pozostaje wyznacznik rzędu dwa, jak w etapie 94 B. Jego współczynniki są co najwyżej wielomianowe w $`A`$ przez §7, również gdy $`M`$ jest rzędu $`N_0`$ razy potęga $`A`$.

### 9. Obliczenie części kwadratowej

*Strona 10 w PDF*

W macierzy dwóch wektorów po przejściu do odwrotności z §8 możemy wstawić $`S_j`$. Koszt w wyznaczniku jest najwyżej $`{\cal P}/N_0`$ przez ograniczone normy wektorów i osłony współczynników z §7. Otrzymujemy zatem

```math
 \det\left(I_2+e^{-t}
 \begin{pmatrix}L_0+L_1 t&V\\ V&0\end{pmatrix}
 \begin{pmatrix}A_j&B_j\\ B_j&C_j\end{pmatrix}\right),
```

gdzie $`A_j,B_j,C_j`$ są sumami $`\sum_{i=j}^q(-1)^{q-i}i^k g^{2i}`$ dla $`k=0,1,2`$. Zastępujemy kres górny przez nieskończoność. Koszt $`O((1+q)^2g^{2q+2})`$ jest mniejszy niż $`N_0^{-2}`$ dla dużych $`r`$, także po pomnożeniu przez $`{\cal P}`$.

Suma geometryczna i jej dwie pochodne dają

```math
 A_j=\tau_j,\quad B_j=\tau_j(j-\xi),\quad
 C_j=\tau_j\big((j-\xi)^2-d_g\big).
```

Zatem $`V^2(B_j^2-A_j C_j)=d_g \tau_j^2 V^2`$. To dowodzi §8. Znak plus przy części kwadratowej może mieć znaczenie dla testu. Przy dużym $`V`$ sama część liniowa nie określa znaku.

W §8 wystarczy badać $`t\ge0`$, choć mały przedział jest ograniczony. Istotnie obejmuje on $`0\le t\le c A^2`$ z pewną stałą $`c>0`$ przez §§1–3. Dla $`t\ge c A^2`$ model spełnia $`R_j(t)=1+o(1)`$ jednostajnie po $`j`$, bo $`|\tau_j|(1+j)`$ jest ograniczone.

## Etap 97. Dwa bloki

### 10. Dodatniość pierwszej pary ogranicza skalę

*Strona 11 w PDF*

Wykażemy, że $`R_0,R_1>0`$ dla wszystkich $`t\ge0`$ pociąga za sobą

```math
 |V|+|L_0|+|L_1|\le C/g^2 .
```

Gdy $`V\ne0`$, wprowadzamy

```math
 U(t)=\tau_0 V e^{-t},\qquad \tau_0=\frac{(-1)^q}{1+g^2},
 \qquad Z(t)=L_0/V+\kappa t-2\xi .
```

Tu $`\tau_0`$ jest współczynnikiem §8 przy $`j=0`$. Otrzymujemy

```math
 R_0=1+UZ+d_g U^2,\qquad
 R_1=1-g^2U(Z+2)+d_g g^4U^2 .
```

Niech $`U_*=(1+g^2)/g^2`$. Jeśli $`U(0)\ge U_*`$, to w pewnym $`t_0\ge0`$ mamy $`U=U_*`$. Wtedy dokładnie

```math
 R_0=U_*(1+Z),\qquad R_1=-(1+g^2)(1+Z).
```

Obie wartości nie mogą być dodatnie. Równość obu zer nie daje sama w sobie ujemnego znaku.

Jeśli $`U(0)\le-U_*`$, bierzemy $`U(t_0)=-U_*`$. Ścisła dodatniość obu wyrażeń wymaga $`-3<Z(t_0)<1`$. Z §6 mamy $`\kappa>1/2`$ dla dużych $`r`$, więc $`Z(t_0+10)>2`$. Natomiast z $`R_0(t_0+10)>0`$ wynika

```math
 Z(t_0+10)<e^{10}/U_*+d_g e^{-10}U_*<1
```

dla dużych $`r`$. Otrzymana sprzeczność daje $`|V|\le C/g^2`$, co zachodzi też przy $`V=0`$.

### 11. Pozostałe rzędy i pas nierozstrzygnięty

*Strona 12 w PDF*

Piszmy $`U=\tau_0 V,\ Y=\tau_0(L_0-2\xi V)`$, również dla $`V=0`$. Z $`R_0(0)>0,\ R_1(0)>0`$ dostajemy

```math
 -1-d_g U^2<Y<g^{-2}-2U+d_g g^2 U^2 .
```

Przez §10 mamy $`|Y|=O(g^{-2})`$ i stąd $`|L_0|=O(g^{-2})`$. Także $`|L_1|=O(g^{-2})`$ przez §6. To kończy dowód osłony §10.

Dla wszystkich $`j\ge2,\ t\ge0`$ z §8 i $`t e^{-t}\le1`$ wynika teraz

```math
 |R_j(t)-1|\le
 C\left((1+j)g^{2j-2}+g^{4j-2}\right)=O(g^2).
```

Zatem wystarczą testy dla $`j=0,1`$. Istotne było sprawdzenie obu tych funkcji dla wszystkich $`t`$, a nie tylko dla jednego wspólnego argumentu.

Jeśli $`R_{\min}>N_\star^{-1+\delta}`$, błąd §8 jest mniejszy niż połowa marginesu dla dużych $`r`$. Wszystkie znaki są ścisłe przez powyższą osłonę i §1, więc $`m(r)\le m`$. Jeśli $`R_{\min}<-N_\star^{-1+\delta}`$, naruszenie występuje w małym przedziale przez §9. Wtedy $`F_r`$ lub $`F_{r-1}`$ jest ujemne, więc $`m(r)>m`$. To dowodzi twierdzenia.

Przy $`|R_{\min}|\le N_\star^{-1+\delta}`$ ten argument nie określa znaku. W szczególności nie zamieniamy warunku koniecznego ze słabymi nierównościami na kryterium wystarczające.

## Etap 97. Użycie testu

### 12. Skończona liczba kandydatów na minimum

*Strona 13 w PDF*

Dla każdego z $`j=0,1`$ współczynniki ze strony tytułowej są

```math
 \alpha_j=\tau_j[L_0+2V(j-\xi)],\qquad
 \beta_j=\tau_j L_1,\qquad \eta_j=d_g \tau_j^2 V^2.
```

Do obliczenia kresu dolnego wystarczają wartość w zerze, granica 1 w nieskończoności oraz wartości w dodatnich rozwiązaniach

```math
 \beta_j-\alpha_j-\beta_j t-2\eta_j e^{-t}=0.
```

Jest to pochodna po pomnożeniu przez $`e^t`$. Przy $`\eta_j>0`$ lewa strona ma ujemną drugą pochodną, więc występują najwyżej dwa rozwiązania. Przy $`\eta_j=0`$ równanie jest liniowe lub stałe. Gdy pochodna znika identycznie, funkcja jest stała.

Dla dwóch kolejnych $`h,h+1`$ pozytywny wynik z marginesem na poziomie $`m=2n-h`$ i negatywny na $`m-1`$ dają dokładnie $`m(r)=2n-h`$. Można także użyć dwóch rozstrzygniętych poziomów obejmujących kilka możliwości i uzyskać przedział dla minimum.

**Zakres obliczeń.** Skończony jest test ekstremów po wyznaczeniu współczynników. Ich definicje nadal zawierają funkcje analityczne i sumy z wcześniejszych etapów, w tym $`b_*`$ z etapu 93 D6. Potrzebują dokładnych obliczeń, szczególnie dla fazy przy zerze. Sam test nie jest certyfikowanym algorytmem dla wskazanego skończonego $`r`$. Do tego należałoby podać jawne stałe w osłonach błędów i kontrolować zaokrąglenia w obliczeniach.
