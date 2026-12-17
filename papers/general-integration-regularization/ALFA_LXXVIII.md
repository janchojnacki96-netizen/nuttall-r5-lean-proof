# Alfa LXXVIII · łączenie dowolnej liczby bliskich wag przed oszacowaniem

17 grudnia 2026 · [Profil](ALFA_LXXVII.md) · [Kontur](ALFA_LXXIX.md) · [Testy](check_alfa_lxxviii.py)

**Klasa funkcji.** Zachowujemy [XXXV §1](ALFA_XXXV.md), także bez (35.2), w szczególności $F>0$ na półosi, wielomianowy wzrost liczby parametrów i współczynników oraz wspólną granicę stopni $d_0$. Ustalamy $0<k<1/2$, $Y=e^{b_0 t^k}$. W
$$
 f(t)=F(t^k)=e^{ct^k}\left(P_1(Y)e^{-a_1Y}+
 \sum_n e^{-A_nY} B_n(A_nY)\right)
$$
pierwszy składnik pozostaje osobno. Po połączeniu równych parametrów i usunięciu zer dzielimy pozostałe wyrazy w kolejności na niepuste skończone grupy. Dla każdej grupy bierzemy
$$
 A_n=\min_{j\in n}a_j,\quad u_n=\log(A_n/a_1)>0,\quad
 h_j=a_j/A_n-1,\quad w_n=\max_{j\in n}h_j,\qquad
 B_n(z)=\sum_{j\in n}P_j(z/A_n)e^{-h_jz}.
\tag{78.1}
$$
Przez $j\in n$ rozumiemy przynależność do grupy numer $n$. Zakładamy $u_n\to\infty$ i $w_n\le e^{-c_0 u_n}$ dla pewnego $c_0>0$ od pewnego miejsca. Dla pojedynczego wyrazu $w_n=0$. Odstępy **wewnętrzne** mogą być dowolnie małe. Warunki na rozdzielenie **grup** i potrzebną szerokość przy dolnym oszacowaniu są w [LXXX](ALFA_LXXX.md).

## 1. Skończony pomiar kasowania

Przy dowolnych rzeczywistych znakach niech $N_n=(d_0+1)\#\{j\in n\}$ i zakładajmy $\limsup(\log N_n)/u_n<1/2$. Liczność nie musi być ograniczona stałą. Definiujemy
$$
 b_{n,l}=[z^l]B_n=
 \sum_{j\in n}\sum_{d=0}^{\min(l,d_0)}
 \frac{[Y^d]P_j}{A_n^d}\frac{(-h_j)^{l-d}}{(l-d)!},\qquad
 E_n^*=\max_{0\le l<N_n}|b_{n,l}|,\quad D_n=\max(0,-\log E_n^*).
\tag{78.2}
$$
Przyjmujemy $0^0=1$. Dla przejrzystości $E_n^*$ to rozmiar grupy, $E_r$ z LXXVII to poprawka minimum.

Jeżeli w grupie wszystkie niezerowe współczynniki mają ten sam znak, można **bez ograniczenia na $N_n$ poza XXXV** użyć zamiast tego
$$
 E_n^*=\max_{0\le d\le d_0}\sum_{j\in n}|[Y^d]P_j| A_n^{-d},\quad
 D_n=\max(0,-\log E_n^*).
\tag{78.3}
$$
Przy obu dopuszczalnych definicjach $\log E_n^*=-D_n+O(1+u_n)$ z założeń XXXV. W (78.3) zachodzi też $\max_{l\le d_0}|b_{n,l}|\ge E_n^*/2$ dla dużych $n$, bo wkład z $d<l$ jest $O(w_n E_n^*)$. Poniżej przy tej opcji używamy $N_n=d_0+1$ w osłonach.

**Lemat dokładny.** W (78.2) mamy $E_n^*>0$. Istotnie $B_n$ spełnia liniowe równanie
$$
 \prod_{j\in n}(\partial_z+h_j)^{d_0+1}B_n=0 .
$$
Zerowe pierwsze $N_n$ dane wymuszałyby $B_n=0$. Kolejno na dodatniej półosi usuwamy najmniejszy wykładnik po pomnożeniu przez jego odwrotny czynnik wykładniczy i przejściu do nieskończoności. Pozostały wielomian musiałby dążyć do zera. Jest to sprzeczne z wyborem grupy. W szczególności dowolnie bliskie różne wagi nie powodują dzielenia przez ich odstępy w poniższej osłonie.

## 2. Kontrola wszystkich następnych współczynników

Pomińmy indeks $n$, weźmy $\delta=\max(w_n,e^{-u_n^2})\le1$ dla dużych $n$. Dla pewnej stałej $C$ niezależnej od liczby wag zachodzi
$$
 |b_l|\le E^*\exp(CN(1+\log(N+1)+u_n^2))
       \frac{(4\delta)^l}{l!}\qquad(l\ge0).
\tag{78.4}
$$
Dla (78.2) liczby $c_l=l! b_l\delta^{-l}$ spełniają rekurencję o pierwiastkach $-h_j/\delta$ z krotnościami $d_0+1$. Po pomnożeniu szeregu formalnego $\sum c_l x^l$ przez $Q(x)=\prod(1+(h_j/\delta)x)^{d_0+1}$ zostaje wielomian stopnia $<N$. Suma modułów współczynników licznika jest co najwyżej $N 2^N\max_{l<N}|c_l|$. Na $|x|=1/2$ mamy $|1/Q|\le2^N$, zaś $\max_{l<N}|c_l|\le N!\delta^{-N}E^*$. Osłona Cauchy'ego daje (78.4). Dla (78.3) wystarczy zastosować bezpośrednio (78.2) po modułach i $l!/(l-d)!\le (1+l)^{d_0}$, z odpowiednią stałą zależną od $d_0$.

## 3. Wielomian do pracy w siodle

Przy $u_n/\log q$ w zwartym podprzedziale $(0,1)$ mamy $N\le q^{\eta}$ dla pewnego $\eta<1/2$, $\delta\le q^{-\xi}$ dla pewnego $\xi>0$. Z (78.4) dla każdego ustalonego $K$
$$
 \sup_{|z|\le K q}|B_n(z)|\le E_n^*\exp(o(q/\log q)).
\tag{78.5}
$$
Do tej osłony nie potrzeba $\xi>1/2$. Jeśli w otoczeniu badanego kontaktu $\xi>1/2$, wybieramy
$$
 \max(\eta,1-\xi,0)<a<1/2,\qquad J=\lceil q^a\rceil,\qquad
 Q_n(z)=\sum_{l=0}^J b_{n,l} z^l .
$$
Dla dużych $q$ istnieje stałe $\omega>0$ takie, że
$$
 \sup_{|z|\le K q}|B_n(z)-Q_n(z)|\le E_n^* e^{-\omega J\log q}.
\tag{78.6}
$$
Rzeczywiście $4eK q\delta/J\le q^{-\omega'}$ z pewnym $\omega'>0$. Stosujemy $l!\ge(l/e)^l$ i sumę geometryczną, a $N(1+\log(N+1)+u_n^2)=o(J\log q)$. Współczynnik $Q_n$ o module co najmniej $E_n^*/2$ istnieje z §1. W szczególności nie obcinamy szeregu tuż po pierwszym niezerowym momencie.

**Znaczenie.** Dalszy dowód wybierze czas tak, by $Q_n$ w siodle nie był zbyt mały względem (78.6). Nie wystarczy sama górna osłona (78.5). [LXXX](ALFA_LXXX.md) kontroluje jednocześnie wszystkie pierwiastki wielomianów i bliskość konkurujących progów. [LXXXIV](ALFA_LXXXIV.md) podaje rodziny z nieograniczoną licznością grup i z kasowaniem dowolnie wielu pierwszych momentów.
