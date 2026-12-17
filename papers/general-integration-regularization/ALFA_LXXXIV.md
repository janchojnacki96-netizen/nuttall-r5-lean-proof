# Alfa LXXXIV · rosnąca liczba wag i kasowanie wielu momentów

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Grupy](ALFA_LXXVIII.md) · [Klasyfikacja](ALFA_LXXXII.md) · [Testy](check_alfa_lxxviii.py)

**Przykłady do audytu.** Dla $0<k<1/2$ i $Y=e^{t^k}$ pokażemy dwie rodziny objęte wynikiem z LXXXI. W pierwszej liczba składników o zgodnych znakach może rosnąć dowolnie w granicach XXXV. W drugiej znaki zmieniają się, liczba wyzerowanych momentów może rosnąć bez ograniczenia i wpływa na wartość współczynnika.

## 1. Dodatnie grupy

Niech
$$
 f(t)=e^{-Y}+\sum_{n\ge1}\sum_{j=1}^{N_n}
  c_{nj}\exp(-e^n(1+h_{nj})Y),
$$
gdzie $c_{nj}>0$, $0=h_{n1}<\ldots<h_{nN_n}\le e^{-n^2}$ oraz $N_n+\sum_j c_{nj}\le e^{A(1+n)}$ przy ustalonym $A$. Przy (78.3) ważna jest tylko **suma** $s_n=\sum_j c_{nj}$. Dla każdego $n$ możemy rozdzielić tę sumę na dowolną dopuszczalną liczbę wyrazów na dowolnych różnych pozycjach w grupie. Jeśli
$$
 \log(1+\max(0,-\log s_n))/n\longrightarrow\gamma<\infty,
$$
to $\lim E_r=\mathcal M_k(\min(1,1/\gamma))$. Istotnie (35.2) zachodzi z ujemną pierwszą pochodną, środki to $u_n=n$, więc działa (77.7) i LXXXI. W szczególności przy $s_n=1$ można mieć $N_n=\lceil e^{10n}\rceil$ i dowolnie nierówne odstępy. Wciąż otrzymujemy $\mathcal C(k)$.

## 2. Zmienne znaki i dowolnie wysoki rząd kasowania

Ustalamy $\gamma>0$, $0\le\lambda<1/2$ oraz
$$
 d_n=\lfloor e^{\lambda n}\rfloor,\quad
 h_n=\exp(-e^{\gamma n}),\quad
 g_n(z)=2^{-d_n}e^{-z}(1-e^{-h_n z})^{d_n}.
$$
Dla dostatecznie dużego stałego $n_0$ kładziemy
$$
 f(t)=e^{-Y}+\sum_{n\ge n_0} g_n(e^nY).
\tag{84.1}
$$
Na rzeczywistej półosi wszystkie grupy są dodatnie. Po rozwinięciu grupa ma $d_n+1$ wykładników $e^n(1+j h_n)$, $0\le j\le d_n$, ze współczynnikami $2^{-d_n}(-1)^j\binom{d_n}{j}$. Ich moduły sumują się do 1. Wybieramy $n_0$ tak, by $d_n h_n<1/2$, zatem nie ma nakładania grup. Liczba wyrazów do progu jest wielomianowa. Dla $z=e^n$ pochodna logarytmiczna po $t^k$ w zerze pojedynczej grupy wynosi
$$
 -z+d_n\frac{h_nz}{e^{h_n z}-1}<-z+d_n<0 .
$$
Stąd zachodzi (35.2).

Dokładny wzór dwumianowy daje w (78.2)
$$
 b_{n,0}=\cdots=b_{n,d_n-1}=0,\qquad
 b_{n,d_n}=(h_n/2)^{d_n},\qquad
 D_n=d_n(e^{\gamma n}+\log2).
$$
Zatem $\log(1+D_n)/n\to\gamma+\lambda$. Liczność spełnia ograniczenie LXXVIII, a $-\log(d_n h_n)/n\to\infty$. Otrzymujemy
$$
 \boxed{\quad\lim E_r(f)=
 \mathcal M_k\left(\min\left(1,\frac1{\gamma+\lambda}\right)\right).\quad}
\tag{84.2}
$$
Oznacza to, że dla tej rodziny próg utraty pełnej stałej jest na prostej $\gamma+\lambda=1/\sigma_k$. Pierwszy wyraz poprawki zależy od tempa zbliżania się wag **i** od tempa wzrostu liczby zerowanych momentów. Przy $\lambda=0$ mamy pary, z nieco inną parametryzacją odstępu niż w (76.1). Dla przykładu $k=1/4,\ \gamma=2.1$ przy $\lambda=0$ zachowujemy pełną stałą, a przy $\lambda=0.4$ dostajemy $R_k(0.4)<\mathcal C(k)$.

Jeśli $k>k_c$ i $\gamma+\lambda\ge1/\sigma_z$, otrzymujemy również projekt (83.2). Dla $\Gamma=\gamma+\lambda>1$ mamy w płaszczyźnie zespolonej
$$
 |g_n(e^nY)|\le
 \exp\big(-c e^{\Gamma n}+C e^n(1+|Y|)\big)
$$
po zwiększeniu $n_0$ lub stałych. Istotnie używamy $|1-e^{-z}|\le |z|e^{|z|}$. Składnik $d_n n$ jest $o(e^{\Gamma n})$, a $d_n\log^+|Y|\le e^n|Y|$ i $d_n h_n<1/2$. Jak w LXXXIII §1 uzyskujemy (83.3) z $\rho=\Gamma/(\Gamma-1)$.

## 3. Dowolne położenia dla maksymalnego kasowania

Nie trzeba równej siatki, aby wyzerować $d$ pierwszych momentów. Dla różnych $0=h_0<h_1<\cdots<h_d$ weźmy
$$
 c_j=\frac{(-1)^d}{T\prod_{i\ne j}(h_j-h_i)},\qquad
 T=\sum_j\frac1{\prod_{i\ne j}|h_j-h_i|}.
$$
Współczynniki mają sumę modułów 1. Przez porównanie współczynnika wiodącego we wzorze interpolacyjnym Lagrange'a otrzymujemy $\sum c_j h_j^l=0$ dla $l<d$ oraz $(-1)^d/T$ dla $l=d$. Stąd w (78.2) pierwszy niezerowy wyraz to $1/(T d!)$, a koszt to $\max(0,\log(Td!))$. Dla dodatniego $z$ ta grupa pomnożona przez $e^{-z}$ jest dodatnia. Dokładniej, całkując kolejne różnice dzielone otrzymujemy
$$
 e^{-z}\sum c_j e^{-h_jz}
 =\frac{z^d}{T}\int_{\substack{t_i\ge0\\\sum_{i=1}^d t_i\le1}}
       \exp\left(-z\left(1+h_0+\sum_{i=1}^d t_i(h_i-h_0)\right)\right)
       dt_1\cdots dt_d .
$$
Wzór wynika indukcyjnie przez całkowanie po $t_d$ przy ustalonych pozostałych współrzędnych. Dwa brzegi dają sympleksy bez $h_0$ i bez $h_d$, po podzieleniu różnicy przez $h_d-h_0$ i uwzględnieniu pochodnej wykładnika. Dla $z>d$ pochodna po $z$ jest ujemna pod całką po włączeniu $z^d$. Można zatem zastąpić grupy w (84.1) takimi układami i stosować (82.1) z ich rzeczywistym kosztem. Przy $h_j=jh_n$ mamy $T=2^d/(h_n^d d!)$, zgodnie z §2.

**Granice klas.** Liczność może rosnąć, lecz dowód nie obejmuje dowolnego tempa wzrostu przy zmiennych znakach ani dowolnej szerokości grup. Dla pojedynczych jednomianów i wybranych regularnych różnic [LXXXV](ALFA_LXXXV.md) rozluźnia ograniczenie na rozstaw środków.
