# Alfa CLII · odcięcie obejmujące zerowy koszt przy końcu

17 grudnia 2026 · B · [Oś](ALFA_CXLIII.md) · [Tempo](ALFA_CXIX.md) · [Minimum](ALFA_CXLVII.md)

**Projekt rozszerzenia.** W założeniach CXLIII zastępujemy (143.1) następującym warunkiem. Piszemy $T=\log r$, $W=\log T$, $Z_i=(1-u_i/T)_+^{1/k}$, $A_i=a_1 e^{u_i}$. Dla dostatecznie dużego stałego $K$ i pewnych $d<1$, $0<\delta_0<1/4$ wymagamy na badanych rzędach
$$
 dT<u_i\le(1+\delta_0)T\quad\Longrightarrow\quad
 \frac T r\left(D_i+(1-1/T)A_i\right)
 \ge \frac2k+K Z_i-\frac{\log W}{8kW} .\tag{152.1}
$$
Wtedy zachodzi (119.1). W (147.1) wystarczy profil grup zatrzymanych do $dT$, po ewentualnym podniesieniu $d$ jak niżej. W szczególności zachowujemy (142.1) przy (147.1) dla pełnego profilu. Warunek (143.1) implikuje (152.1) po podniesieniu $d$.

## 1. Jednostajny zapas na pionie

Pracujemy na poziomach używanych w CXIX i CXLVII przy $p\le r+1$ w pasie (36.1). Wystarcza $q\ge q_J-O(r^{1-\delta}/T+1)$ dla stałego $\delta>0$, $q=r+O(r/T)$. Stąd przez (105.1)
$$
 s\ge (1-o(1))/(kTW),\qquad s=O(1/T).
$$
Konstrukcja $q_S$ używa tylko zatrzymanej listy i nie potrzebuje osłony ogona dla $q<q_J-O(r^{1-\delta}/T+1)$.

W (36.2) reszta $O(\varepsilon^2)$ w pierwszym wzorze jest jednostajna dla wszystkich $l\ge1$. Dla ograniczonych $l$ wynika to z tamtego wzoru. Dla $l$ powyżej ustalonej dużej stałej dodajemy do $D$ składnik $2s\log l$. W (36.3) pozostają $-\Re\ell$, $-2s\log|a/l+ib|$ oraz $\Re R$ z argumentem odwrotnym $(a+ibl)^{-1}$. Wszystkie mają ograniczone drugie pochodne parametrów na zwartej karcie $1/l$ zawierającej zero przez analityczność na stałym obwodzie. Części liniowe identyfikujemy w każdym skończonym $l$ przez (36.2). Przesunięcie o $\varepsilon^5$ jest dopuszczalne także tu.

W CXLIII §2 różnica $z(2-\sqrt{1-z^2})-\arcsin z$ ma pochodną $\ge z^2$, zatem $1-U(l)\ge1/(3l^2)$. Ponadto $1+A_3(l)\ge\log l$. Zachowujemy $-s\log l$ dla całkowalności. Przy $l\ge W^{1/3}$ pozostałe $s\log l$ daje co najmniej $(1-o(1))\log W/(3kTW)$. Przy mniejszych $l$ wystarcza $2\varepsilon/(3W^{2/3})$. Na pionach przy małych $x,\theta\ge0$ otrzymujemy więc
$$
 \frac{qT}{r}(D(w)+ux)
 \le 2/k+C(x+\theta)+O(W/T)-\frac{\log W}{4kW}
 -\frac{qT}{r}s\log l .\tag{152.2}
$$
Na łuku mamy tę samą osłonę bez ostatniego wyrazu przez stały zapas $\pi-2<2$ z CXLIII. Tu $u=\Re w$.

## 2. Zanik na osi i skok

Stosujemy podział z CXVIII §1. Już dla $A_iY>rT$ wystarczy połowa pierwotnego zaniku przy $Y\le r^2$, bo koszt drogi jest $\exp(O(q))$. Dla $Y>r^2$ stosujemy tamten argument bez zmian. Przy $A_iY\le rT$ mamy
$$
 \theta+(1-\theta)x\le ((T-u_i+W-\log a_1)/L)^{1/k}
 \le C_k(Z_i+(W/T)^{1/k}).
$$
Zatem $x,\theta$ są małe po podniesieniu $d$. Wybieramy $K$ większe od stałej przy $Z_i$ po wstawieniu do (152.2). Z (78.4) jak w CXLIII koszt poza $-D_i-(1-4\delta_i)A_iY$ wynosi $o(r/T^2)$ przez $N_i\le r^{(1+\delta_0)/2+o(1)}$ lub stałą liczbę danych. Ponieważ $\delta_i=\max(w_i,e^{-u_i^2})=o(1/T)$, możemy użyć (152.1). Po sumowaniu i całkowaniu błąd w wariacji wynosi
$$
 O(\exp(-c r\log W/(TW))).
$$
Czynnik $l^{-qs}$ kontroluje długość pionów. W (23.3) wystarcza taki zapas.

Na krótkim skoku $z-\rho\le q^{-1/2}$ mamy $|Y-1|=O(Tq^{-k/2})=o(1/T)$, więc $\Re Y-4\delta_i|Y|\ge1-1/T$ również na obu brzegach. Dla większych $A_i$ poza zakresem (152.1) używamy bezpośrednio zaniku. Przy $\theta=O(T^{-2})$ maksimum z (38.2) po pomnożeniu przez $qT/r$ wynosi najwyżej $2/k-c_0$ dla pewnego $c_0>0$ przez dolną granicę $s$. Całkowanie jak w CXLIII §3 przywraca pełny krótki skok. Dalej pracujemy na zatrzymanej sumie jak w CXVIII §2.

## 3. Porównanie profili

Niech $M_d$ oznacza (77.5) po odcięciu. Dla $x=u_i/T\in(d,1)$ mamy $v_x R_k(x)\le1$ przy $d$ bliskim 1. Istotnie $l\alpha=1+O(Z_i)$ i $l Z_i^{1-k}\asymp Z_i^{1/2-k}$. Jeżeli $A_i\ge r/T^3$, to $1-x\le(3W+O(1))/T$, czyli $v_x\ge(W-\log W-O(1))/(2k)$. Wkład jest najwyżej $(2k+o(1))/W$. Dla $A_i<r/T^3$ dodatni wkład wymaga $K Z_i\le\log W/(8kW)+O(T^{-2})$ przez (152.1). Wtedy $v_x\ge(\log W)/3$ i wkład jest najwyżej $(3/16+o(1))/W$. Obie stałe są mniejsze od 1. Zatem
$$
 \max(M_d,J)=\max(M,J)
$$
dla dużych rzędów. W całym dowodzie CXIX stosujemy $P_r=M_d+O(W/T)$ na zatrzymanej liście. Dopiero na końcu używamy tej równości maksimów. Analogicznie CXLVII wymaga tylko zapasu nad $M_d$.

**Przykład.** Dla funkcji z CXIX §3, $D_i=0$, $u_{i+1}=u_i^2$, $a_1=1$, wybierzmy $r_i=\lfloor b u_i e^{u_i}\rfloor$ z $0<b<k/2$. W badanym oknie jest tylko grupa $i$, $A_iT/r_i\to1/b>2/k$, $Z_i\to0$. Poprzednie grupy dają $M_d=O(T^{-1/2})$ przez (89.5) lub zero. Działają (119.1) i dokładne (142.1), choć (143.1) zawodzi. Przy $b=k/2$ również działa (152.1), bo błąd $O(W/T)$ i $K Z_i$ są mniejsze niż $\log W/(8kW)$. Ta sama metoda nie obejmuje dowolnego $b>k/2$.
