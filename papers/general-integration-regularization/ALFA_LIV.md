# Alfa LIV · dolna granica dla pełnej theta i porównanie z dowolnym stałym obcięciem

17 grudnia 2026 · [Punkt 2](STATUS.md) · [Wybór maksimum](ALFA_LII.md) · [Miary](ALFA_LIII.md) · [Testy](check_alfa_lii_liv.py)

**Twierdzenie LIV.1 · projekt dowodu do audytu.** Dla $f_k(t)=\Phi(t^k)$ oraz ustalonego $0<k<1/2$ przyjmujemy analizę macierzy odniesienia z XX.2, XXIII, XXXVI, XLIV i osłony z LII–LIII. Wtedy

$$
m_{f_k}(r)=2r+\left(\frac{2\mathcal C(k)}k+o(1)\right)\frac r{\log r}.
\tag{54.1}
$$

W szczególności nadwyżka jest dodatnia od pewnego rzędu. Przy $k=1/4$ współczynnik należy do $(2.140416,2.140424)$ przez (44.7). Nie podajemy efektywnego rzędu początkowego. Poniższe rozumowanie jest dolnym oszacowaniem przez dwa czasy i jeden rozmiar $p\le r$. Nie zakłada ostrości argumentu z modułem w XLIV.

## 1. Wybór rozmiaru przy każdym dużym r

Ustalamy $\theta_0$ z LII.1. Dla rzeczywistego $q$ niech $L=L(q,\theta_0)$,
$$
p_0(q)=q\left(1-\frac{\widehat C(\theta_0,1/L)}{kL}\right)
$$
i niech $J(q)$ będzie dane przez (52.9). Mamy $p_0'=1+O(1/L)$. Dla każdego dużego całkowitego $r$ niech $p_0(Q)=r$. W przedziale
$$
 Q-2Q^{1-\gamma/2}\le q\le Q-Q^{1-\gamma/2}
$$
zmiana $J$ wynosi $Q^{\gamma/2+o(1)}$ przez (52.9). Bierzemy $q'$ z $J(q')=j$ całkowitym. Zaokrąglamy $q'$ do najbliższego **całkowitego** $q$, po czym bierzemy $m=2q$ oraz $p=\lfloor p_0(q)\rfloor$. Zatem $p\le r$, $r-p=o(r/\log r)$ i
$$
\frac{k\log r}{2r}(m-2r)\longrightarrow C_{\theta_0}.
\tag{54.2}
$$
Po zaokrągleniu przy $\theta_0$ mamy $X_j-\widehat X=O(1/(qL))$, $C-\widehat C=O(L/q)$. W pierwszym oszacowaniu użyliśmy $\log j-\log J(q)=O(1/q)$. Z (52.6)–(52.7) wynika $q\Re F_{*,j}=O(1)$.

W całym przedziale $|\theta-\theta_0|\le D L^2/q$ dla dowolnego ustalonego $D$ zmieniają się $X_j,C,\widehat X,\widehat C$ o co najwyżej $O_D(L^2/q)$. Dlatego $|T_X(X_j)|=O_D(L^2/q)$. Przy każdym innym indeksie $n$ z $X_n\in I_0$ mamy $|X_n-X_j|\ge c/(Lj)$ z (52.4) przez $|\log(n/j)|\ge c/j$. Błąd pierwszej pochodnej jest mniejszy od tej odległości o czynnik dążący do zera. Ścisła wklęsłość daje
$$
q\Re(F_{*,n}-F_{*,j})\le -c q\varepsilon (X_n-X_j)^2
 \le -q^{1-2\gamma+o(1)}.
\tag{54.3}
$$
Liczba składników jest wielomianowa, a $q\Re F_{*,j}=O_D(\log q)$ przez (52.8). W (53.1) można zatem włączyć wszystkie pozostałe indeksy do miary o wariacji mniejszej od każdej odwrotnej potęgi $q$. To uzasadnia osobno wyeliminowanie możliwości kasowania między kolejnymi indeksami.

## 2. Dopasowanie modułu i fazy

Korzystamy z $K_*$ z (20.3), z funkcją $\mathcal D$ dla $f_0$ z (36.8). Wprowadźmy
$$
Z_j=(qj)^{-1/2}\mathcal A_j K_*(w_{*,j},w_{*,j})\exp(q F_{*,j}).
$$
Czynnik poza wykładnikiem i $(qj)^{-1/2}$ jest ograniczony z góry i oddzielony od zera, bo $ig'(w_*)=-b/(2((w_*-a)^2+b^2))$ ma niezerową granicę. Jego logarytm ma ograniczoną pochodną po $\theta$ przy ustalonych $p,q,j$, przez (53.3), kartę siodła, (52.4) i całkę na stałym obwodzie dla $\mathcal D$. Nie różniczkujemy błędu modelu ani zaokrąglenia w interpolacji (36.6).

Przy $\theta_0$ logarytm modułu $Z_j$ wynosi $-\tfrac12\log(qj)+O(1)$. Z (52.8) pochodna po $\theta$ tego logarytmu wynosi $-(c_1+o(1))q\varepsilon$, a pochodna ciągłego argumentu $-(c_2+o(1))q$ z $c_1,c_2>0$. Zatem dla dostatecznie dużego $D$ w **środkowej połowie** przedziału z §1 istnieje czas z $|Z_j|=1$. W odległości $O(1/q)$ od niego można wybrać dwa czasy z
$$
 Z_j(\theta_+) =1+o(1),\qquad Z_j(\theta_-)=-1+o(1).
\tag{54.4}
$$
Istotnie argument przebiega pełny obrót, a koszt zmiany logarytmu modułu to $O(\varepsilon)$. Oba czasy odpowiadają rzeczywistym $t>0$ przez (36.1). Dla ustalonego $\theta_0$ nie dotykamy punktu rozgałęzienia w zerze.

## 3. Znak wyznacznika

Przy obu czasach wariacja pozostałej pary jest $O(1)$ przez (53.1). Stosujemy rozwinięcie skończonego rzędu z XX §4 i lemat XVIII §3. W lematach zamiast odcinków można wziąć dyski z LIII. Dowód używa tylko osłon różnic wierszy i kolumn po cięciwach, które leżą w tych dyskach. Wariacja poza nimi jest $O_N(q^{-N})$ dla każdego $N$ przez (54.3) i (53.1), a jądro na pozostałych parach ma osłonę z (23.3). Zatem przy $Q_M=\det M/\det M^\circ$ dostajemy
$$
Q_M=|1+Z_j|^2-\beta^2|Z_j|^2+o(1),\qquad
\beta^2=\frac{4d_+d_-}{(d_++d_-)^2},
\quad d_\pm=|w_{*,j}-(a\pm ib)|.
\tag{54.5}
$$
To algebra z XVIII §3 przed rozwinięciem dla siodła bliskiego końcowi. Tutaj $w_*\to 2i\cosh v_0$, $a\to0$, $b\to2$, więc
$$
\beta^2\to 1-\cosh^{-2}v_0=\tanh^2 v_0\in(0,1).
$$
W pierwszym czasie iloraz jest dodatni, w drugim ujemny. Macierz $M^\circ$ jest rzeczywista przez symetrię, ciągła po $\theta$ przez (36.6) i odwracalna przez XLIV §2 w całym małym przedziale. Jej wyznacznik ma jeden znak. **Jeden z dwóch podpisanych wrońskianów jest więc ściśle ujemny** przez (31.1), bez konieczności ustalania znaku odniesienia poza badanym przedziałem.

Z XXI §1 i dziedziczenia znaku po całkowaniu mamy $m_{f_k}(r)>m$. Z (54.2) granica dolna w (52.1) jest co najmniej $C_{\theta_0}$. Dopiero teraz wysyłamy dopuszczalne $\theta_0$ do zera. Z LII §1 otrzymujemy dolną granicę $\mathcal C(k)$. Górną daje XLIV.1. To kończy argument za (54.1).

## 4. Pełna suma a stałe obcięcie

Dla sumy pierwszych $J$ wyrazów theta oznaczmy minimum przez $m_J$. Dla ustalonego $J\ge2$ z [XLI](ALFA_XLI.md) wynika
$$
m_{f_k}(r)-m_J(r)\sim
\frac2k\big(\mathcal C(k)-\max(0,P(1-k)-1)\big)\frac r{\log r}.
\tag{54.6}
$$
Dla $J=1$ w nawiasie zostaje $\mathcal C(k)$. Wszystkie współczynniki są ściśle dodatnie przez (41.8). Dla $k=1/4$ przy $J\ge2$ współczynnik wynosi $8\mathcal C(1/4)-(3\pi-8)$ i leży między $0.71563$ a $0.71565$. Obcinanie do **dowolnej stałej liczby** składników zmienia zatem pierwszy wyraz poprawki. Dla $k$ dążącego do połowy od dołu po przejściu do granicy w $r$ można zastosować (41.9). Nie przestawiamy tych granic.

**Zakres i ryzyko.** Najważniejsze do niezależnego audytu są lokalne użycie XLIV §2 bez ścisłości w $X_0$, deformacje z LIII §§3–4 i oddzielenie sąsiednich indeksów po obu zaokrągleniach. Wynik nie wymaga niezależności statystycznej faz. Nie twierdzimy, że dla każdego rzędu wystarcza świadek rozmiaru $p=r$, ani że pozostałe szeregi z XXXV mają taki sam drugi wyraz.
