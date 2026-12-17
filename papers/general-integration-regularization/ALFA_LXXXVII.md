# Alfa LXXXVII · okresowa poprawka od całkowitego numeru pary

17 grudnia 2026 · [Punkty 2 i 7](STATUS.md#kolejnosc) · [Stała](ALFA_LXXXIII.md) · [Próg](ALFA_LXXXVI.md) · [Testy](check_alfa_lxxxvi_lxxxvii.py)

**Projekt twierdzenia.** W rodzinie $f_-$ z (76.1) zakładamy argument (86.1) i dodatnią wartość $c$ w (83.1). Piszemy $T=\log r$, $s=\min(\sigma_k,1/\gamma)$, $c=R_k(s)$, $a=R_k'(s)$, $v_s$ jak w (77.3). Symbol $s$ w tej notatce oznacza położenie maksimum w skali indeksu. Przy zerowym czasie $L=L(q,0)$ jest określone przez $e^L=q/(kL)$. Niech
$$
 A_k(s)=\frac{1}{v_s}
 \left.\frac{\partial}{\partial z}\left[\frac{k}{2z}
       \Re F_*(X,c,0,z)\right]\right|_{z=0},
 \qquad X=(1-s)^{1/k},\qquad z=1/L .
\tag{87.1}
$$
Tutaj $F_*$ zapisano z argumentami z (52.6), po usunięciu osobliwości w nawiasie. Pochodna jest przy **stałych** $X,c$. Jest to skalar z drugiego wyrazu działania. Nie utożsamiamy go z pochodną modelu wiodącego. W [LXXXVIII](ALFA_LXXXVIII.md) obliczamy go za pomocą całek jednowymiarowych.

Dla $\gamma\sigma_k>1$ mamy $a>0$. Definiujemy funkcję okresową
$$
 b=\frac{k}{2v_s},\qquad f(x)=a x-b e^{\gamma x},\qquad
 \Pi(y)=\max_{j\in\mathbb Z} f(j-y).
$$
Przy $\gamma\sigma_k\le1$ przyjmujemy $\Pi=0$ i wtedy $a=0$. Otrzymujemy
$$
 \boxed{\begin{aligned}
 E_r={}&c+\frac{(c-sa)\log T}{T}\\
 &+\frac{(c+sa)\log k+c^2/k+A_k(s)+\Pi(s(T-2\log T))}{T}
 +o(1/T).
 \end{aligned}}
\tag{87.2}
$$
W samym minimum składnik okresowy ma skalę $2r/(k\log^2 r)$. Zaokrąglenie poziomu całkowania do liczby całkowitej jest na tej skali pomijalne. Źródłem oscylacji jest wybór składnika szeregu.

## 1. Który indeks wygrywa

Bierzemy $q=q^\#$ z (86.2). Wówczas $q/r=1+c/(kT)+o(1/T)$ z (83.1) i (86.1), a $L=T-\log T-\log k+o(1)$. Na stałym otoczeniu $s$ równanie (80.2) przy $\theta=0$ daje dla $\sigma=n/L$
$$
 C_n=R_k(\sigma)-\frac{kLD_n}{2q v_\sigma}+O(1/L).
\tag{87.3}
$$
Przy $\sigma\to s$ i $kLD_n/(2q)\to0$ ostatni wyraz równa się $A_k(s)/L+o(1/L)$ przez (87.1), gdyż pochodna głównej części po $C$ to $-v_\sigma$. Każdy maksymalizator spełnia oba warunki z dowodu (82.3), z równoważnym użyciem $L$ i $\log q$. Mamy $D_n=e^{\gamma n}+o(1)$.

Dla $\gamma\sigma_k<1$ wystarczy najbliższa liczba całkowita do $L\sigma_k$, wtedy koszt jest wykładniczo mały, a strata w $R_k$ jest $O(1/L^2)$. Przy równości bierzemy $\lfloor L\sigma_k-3\sigma_k\log T\rfloor$. Koszt jest $O(T^{-3})$ przez $q=kLe^L$, strata $O(\log^2 T/T^2)$. Z drugiej strony $R_k\le c$ i koszt jest nieujemny. W obu przypadkach $P(q)=c+A_k(s)/T+o(1/T)$ w notacji (86.2).

Niech teraz $\gamma\sigma_k>1$. Piszemy $y=s(T-2\log T)$ i $x=n-y$. Dla każdego ograniczonego $x$
$$
 \sigma=s+\frac{x-s\log T+s\log k+o(1)}{T},\qquad
 \frac{kLD_n}{2q v_\sigma}=\frac{b e^{\gamma x}}{T}(1+o(1)).
$$
Porównanie z $n=\lfloor y\rfloor$ wymusza ograniczoność $x$ dla maksymalizatora. Istotnie $\sigma\to s$ i lokalnie $a/2\le R_k'\le 2a$. Przy $x\to-\infty$ strata po pomnożeniu przez $T$ rośnie liniowo, a zysk z usunięcia kosztu jest ograniczony. Przy $x\to+\infty$ wzrost $R_k$ po tym samym mnożeniu jest co najwyżej liniowy, a koszt jest co najmniej $c_1 e^{\gamma x}$ z $c_1>0$. Błędy w (87.3) po pomnożeniu są ograniczone. Zatem wystarcza wspólny ograniczony przedział, który można powiększyć także do objęcia wszystkich maksimów funkcji $f(j-y)$. Dostajemy
$$
 P(q)=c+\frac{-sa\log T+sa\log k+A_k(s)+\Pi(y)}{T}+o(1/T).
$$
Wreszcie z (86.1) i (86.2) mamy $E_r=(T/L)(q/r)P(q)+o(1/T)$. Mnożenie rozwinięć daje (87.2).

## 2. Rozpiętość oscylacji bez znajomości $A_k$

Dla $a>0$ połóżmy
$$
 x_0=\frac1\gamma\log\frac{a}{b(e^\gamma-1)},\qquad
 x_m=\frac1\gamma\log\frac{a}{b\gamma}.
$$
Różnica $f(x+1)-f(x)$ jest dodatnia dla $x<x_0$, zerowa w $x_0$, dalej ujemna. Dlatego
$$
 \Pi(y)=f(\lceil y+x_0\rceil-y),\qquad
 \max\Pi-\min\Pi=
 \frac a\gamma\left[\log\frac{e^\gamma-1}{\gamma}-1+
                 \frac{\gamma}{e^\gamma-1}\right]>0.
\tag{87.4}
$$
Istotnie $x_0<x_m<x_0+1$, a oba końce mają tę samą wartość. Funkcja $\Pi$ jest ciągła, okresu 1. Argument $s(T-2\log T)$ rośnie od pewnego miejsca do nieskończoności z dodatnimi przyrostami dążącymi do zera. Każda faza jest więc osiągana granicznie na podciągu całkowitych rzędów. W szczególności dla
$$
 V_r=(\log r)(E_r-c)-(c-sa)\log\log r
$$
różnica $\limsup V_r-\liminf V_r$ wynosi dokładnie (87.4). Ten wniosek nie wymaga obliczenia $A_k(s)$. Nie twierdzimy, że fazy mają jednakowe częstości naturalne.

## 3. Częstości przy ważeniu odwrotnością rzędu

Dla każdej ciągłej funkcji $\varphi$ okresu 1 mamy
$$
 \frac{1}{\log N}\sum_{3\le r\le N}\frac{\varphi(s(\log r-2\log\log r))}{r}
 \ \longrightarrow\ \int_0^1\varphi(u)\,du .
\tag{87.5}
$$
Istotnie w zmiennej $T=\log r$ kolejne odcinki mają długość $1/r+O(1/r^2)$. Jednostajna ciągłość pozwala zastąpić sumę całką z błędem $o(\log N)$ przed normalizacją. Po pominięciu stałego początku i zmianie zmiennej na $y=s(T-2\log T)$ mamy $dT/dy\to1/s$. Uśrednienie po pełnych okresach daje (87.5). Wobec (87.2) rozkład $V_r$ z tymi wagami jest więc w granicy rozkładem stałej $(c+sa)\log k+c^2/k+A_k(s)$ plus $\Pi(U)$ dla jednostajnego $U$ na $[0,1]$.

**Do audytu.** Skontrolować niezależnie wzmocnienie (86.1), znak przy $sa\log k$ i sprawdzić (88.1) na dokładnym potencjale. Wyniki tej notatki nie są potrzebne do (83.1) ani do (83.2).
