# Alfa LXXIV · wybór pary poziomów z danych w zerze

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Test wypukły](ALFA_LXXI.md) · [Faza](ALFA_LXXII.md) · [Kontrole](check_alfa_lxx_lxxii.py)

**Wzmocnienie (71.1) w projekcie dowodu.** Przy założeniach LXXI dla jednej wagi XL.1, parzystego $k$ i dostatecznie dużego $r$ piszmy $U=\lceil m_0+2/B_0\rceil$. Oznaczamy przez $+$ parę $(p,m)=(r,U-1)$, przez $-$ parę $(r-1,U-2)$. Wszystkie symbole w (71.4)–(71.5) liczymy dla właściwej pary. Zdefiniujmy
$$
 J_+=2a_+ R_+\sin y_+,\qquad
 R_\pm=|Z_\pm|,\quad y_\pm=\arg Z_\pm,\quad a_\pm=-\Im T_{*,\pm}/\Re T_{*,\pm}.
$$
Tu $a_\pm$ oznaczają współczynniki z (71.2). Wystarcza następująca reguła dla każdego dostatecznie dużego $r$, również w pasach wyłączonych w (72.2).

| Dane | Pozostałe możliwości |
|---|---|
| $T_{r,U-1}(0)<0$ | $U$ |
| $T_{r,U-1}(0)\ge0$ i $J_+\le1/2$ | $U-2,U-1$ |
| $T_{r,U-1}(0)\ge0$ i $J_+>1/2$ | $U-1,U$ |

Wystarczy więc jedno sprawdzenie znaku w zerze i skalar z siodła. Dla ostatniego wiersza można nawet pominąć sprawdzenie znaku, jeżeli celem jest wyłącznie wybór pary. Można też zastąpić warunek $J_+\le1/2$ przez $\mathcal A'_+(0)\ge0$ i warunek przeciwny przez $\mathcal A'_+(0)<0$. W tej wersji stosujemy dokładną pochodną z LXXI §2.

## 1. Porównanie dwóch sąsiednich rozmiarów

Z (70.4) mamy
$$
 \log R_\pm=\ell_0(m_0-U+1)+o(1),\qquad R_-/R_+\to1,
 \qquad R_\pm=O(B_0/\varepsilon_0).
$$
Oznaczamy $\varepsilon_0=\varepsilon(q_0,0)$. Z (71.2) oraz LXXII §2 otrzymujemy
$$
 a_\pm\sim\pi\varepsilon_0/2,\qquad
 y_-=y_++\pi+O(\varepsilon_0)\pmod{2\pi},\qquad
 \delta_\pm R_\pm^2=O(\varepsilon_0 B_0)=o(1).
\tag{74.1}
$$
Czynnik $(-1)^p$ odpowiada za zmianę znaku. Przy $J_+\le1/2$ z (71.5) wynika
$$
 \mathcal A'_+(0)/C_+
 =1-J_+-\delta_+R_+^2+O_{\log}(q^{-1/5})>0.
\tag{74.2}
$$
Tutaj $C_+$ to dodatnia stała z (70.5), a w błędzie wchłonięto $R_+$. Przez wypukłość wystarczy wtedy znak $\mathcal A_+(0)=T_{r,U-1}(0)$. Pierwsze dwa wiersze wynikają z LXXI. Pozostaje wykluczyć najniższy poziom, gdy $J_+>1/2$.

## 2. Konieczny warunek najniższego poziomu

Pokażemy silniejszy fakt. Wzdłuż dowolnego ciągu z $m_f(r)=U-2$ zachodzi
$$
 \limsup J_+\le0.
\tag{74.3}
$$
W przeciwnym razie na podciągu $J_+\ge c_0>0$. Oznaczmy $D=a_-R_-$. Z (74.1) mamy $D\ge c_0/3$ dla dużych $r$. Ponieważ badamy rozmiar $r-1$ na poziomie $U-2$, podpisany wrońskian dla pary $-$ musi być dodatni na otwartej półosi i logarytmicznie wklęsły przez LXVII. Po wyłączeniu stałej i wykładnika liniowego to samo dotyczy funkcji
$$
 F_r(s)=e^{-b_-^2 v^2/8}
 \left[1+2R_-e^{-s}\cos(y_-+a_-s)+\delta_-R_-^2e^{-2s}
             +O_{\log}(q^{-1/5})\right],\qquad v=s/\Re T_{*,-}.
$$
Mamy $D=O(B_0)$.

Jeżeli na podciągu $D\to\infty$, bierzemy $s_0=\log D\to\infty$. Na skali $s=s_0+u$ otrzymujemy dokładnie (71.3), tym razem z $s_0=O(\log B_0)$. Cały argument trzech punktów z LXXI §1 stosuje się bez zmiany. Także dodatkowe przesunięcie o co najwyżej $B_0+O(1)$ mieści się w oknie. Otrzymujemy sprzeczność.

Pozostaje podciąg z $D\to D_0\in(0,\infty)$. Wtedy $R_-\to\infty$. Piszmy $x_r=R_-\cos y_-$. Jeżeli $x_r\to-\infty$, wartość przy $s=1$ staje się ujemna, bo zmiana $R_-\cos(y_-+a_-s)$ jest co do modułu co najwyżej $Ds$. Jeżeli $x_r\to+\infty$, przy $s=\log x_r+z$ dla ograniczonego $z$ mamy granicę $1+2e^{-z}$, sprzeczną z (67.3). Istotnie $\log x_r\le B_0+O(1)$ i $D\log x_r=o(x_r)$.

W ostatnim przypadku przechodzimy do $x_r\to x$ skończonego. Wówczas $\cos y_-\to0$, a $J_+\ge c_0$ i (74.1) wymuszają $\sin y_+\to1$, $\sin y_-\to-1$. Dla każdego ustalonego $s>0$ mamy
$$
 F_r(s)\longrightarrow F(s)=1+2e^{-s}(x+D_0s).
$$
Na dostatecznie dalekiej półosi $F>1$ i $F\to1$. To przeczy logarytmicznej wklęsłości przechodzącej do granicy na każdym zwartym przedziale tej półosi. Istotnie $\log F$ jest tam dodatni i dąży do zera, więc ma ujemne nachylenie pewnej siecznej. Wklęsłość wymuszałaby spadek co najmniej liniowy dalej. Otrzymaliśmy (74.3).

## 3. Jak użyć reguły

Z (74.3) wynika ostatni wiersz tabeli. Dla wersji z pochodną dokładną stosujemy (74.2) jako równość z resztą. Pochodna ujemna wymusza $J_+>1/2$ dla dużych $r$. Pochodna nieujemna wystarcza do minimalizacji w zerze bez przybliżeń.

Stałą $1/2$ można zastąpić dowolną ustaloną liczbą z $(0,1)$. Na przykład osłona $J_+\le 2/3$ wystarcza do wyboru drugiego wiersza przy nieujemnym znaku, a osłona $J_+\ge1/3$ wyklucza najniższy poziom. Gdy obowiązują obie osłony i znak jest nieujemny, jedyną możliwością jest $U-1$. To pozwala użyć przedziału dla $J_+$ bez rozstrzygania dokładnej równości z $1/2$.

Do wyboru spośród pozostałej pary stosujemy [LXXI §3](ALFA_LXXI.md). W żadnym z przypadków nie potrzeba więcej niż dwóch minimalizacji we wnętrzu. Nadal brakuje efektywnego rzędu początkowego i niezależnej kontroli wejść analitycznych. Reguła nie zamienia obliczenia zmiennoprzecinkowego blisko zera w certyfikat.
