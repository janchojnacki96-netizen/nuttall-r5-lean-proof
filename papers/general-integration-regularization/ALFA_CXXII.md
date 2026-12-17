# Alfa CXXII · dokładna całka na nieruchomym wycinku

17 grudnia 2026 · [Ustawienie](ALFA_CXXI.md) · [Drogi](ALFA_LXXIX.md) · [Dalszy krok](ALFA_CXXIII.md)

**Cel.** Przy zmianie parametrów będziemy różniczkować całkę po jednej ustalonej drodze. Wycięcie jej granic wymaga błędu bezwzględnego, gdyż wariacja w środku może być wielka.

## 1. Droga i miara

Przyjmujemy dane CXXI. Przez $y$ oznaczamy zmienną całkowania oznaczaną $x$ w (36.1), przez $u$ zmienną (52.4) po zastąpieniu $2\log j$ przez $b(\log n)$. Niech
$$
 A(w)=2G(w)-\ell_{\rm RH}-2\log w,\qquad
 \Psi(w,y)=A(w)+wy-\varepsilon e^u,
 \quad u=L((\theta+(1-\theta)y)^k-1)+b(\log n).
$$
Stałą $\ell_{\rm RH}$ z (36.3) odróżniamy od funkcji kosztu $\ell$. Używamy gałęzi od prawej jak w LII. Litera $A$ oznacza działanie, a nie koniec łuku. Niech indeks $b$ przy parametrach oznacza punkt bazowy $(q,\lambda_0,\theta_0)$.

Zatrzymujemy indeksy z $|x_n-s|\le h$ przy małym stałym $h>0$. Na górze w punkcie bazowym wybieramy dla każdego takiego indeksu mały **stały** prostokąt z LIII §§3–4
$$
 u=u_{*,n}+(1-i\kappa)t_1,\qquad
 y=y_b(u),\qquad w=w_b(y)+(-1+i)t_2,\qquad
 |t_1|\le h_1,\quad |t_2|\le h_2 .\tag{122.1}
$$
Tutaj $w_b(y)$ rozwiązuje $A_b'(w)+y=0$. Znak i orientacja są te same co w LIII. Przyjmujemy $0<\kappa<1/2$. Wszystkie $w$ leżą wewnątrz małego dysku $D$ o środku $w_0=2i\cosh v_0$ z CXXI, ze stałym zapasem od brzegu. Najpierw wybieramy $D$ i nieco większą kartę z dala od $K$, końców i zera, potem zmniejszamy $h,h_1,h_2$. Możemy wybrać $D$ dowolnie mały, niezależnie od $q$.

Na sumie tych prostokątów, licząc każdy raz z własną etykietą $n$, bierzemy miarę
$$
 d\nu_n=d_n \sqrt{\frac{q}{2\pi\varepsilon_b}}
     \exp\left(q\Psi_b(w,y)-n\ell(\log n)\right)\frac{dw\,dy}{2\pi i},
 \qquad \nu=\sum_n\nu_n .\tag{122.2}
$$
Zapis $dw\,dy$ oznacza jakobian w całce iterowanej. W tej rodzinie $N_0=1$ w (36.1). Z LIII spadek względem siodła jest co najmniej $c_1(R t_1^2+q t_2^2)$ w wykładniku. Ponadto
$$
 |w-w_{*,n}|\le C(|t_2|+|t_1|/T).
 \tag{122.3}
$$
To wynika z $y_b'(u)=O(1/T)$ i ograniczenia pochodnej $w_b(y)$.

## 2. Zmiana parametrów przy zachowaniu fizycznego argumentu funkcji

Dla nowych danych $(q',\lambda',\theta')$ piszemy $t'=\theta' T_0'$, $D'=T_0'-t'$, $D_b=T_{0,b}-t_b$, $\sigma=D'/D_b$, $\tau=(t'-t_b)/D_b$. Te $D',D_b$ są długościami, dysk oznaczamy zawsze bez indeksu. Podstawiamy
$$
 y'=(y-\tau)/\sigma,\qquad w'=\sigma q w/q'.
$$
Wówczas $t'+D'y'=t_b+D_b y$, $q'w'y'=qw(y-\tau)$, $dw'\,dy'=(q/q')dw\,dy$. Czynnik z oryginalnej wagi jest ten sam, gdyż $q'\varepsilon' e^{u'}=q\varepsilon_b e^u$. Zatem nową górną miarę w tych współrzędnych otrzymujemy przez mnożenie (122.2) przez
$$
 B(w)=\frac{q}{q'}\sqrt{\frac{q'\varepsilon_b}{q\varepsilon'}}
 \exp\left(q'A_{\rm new}(\sigma q w/q')-q A_b(w)-q\tau w\right).
 \tag{122.4}
$$
Jest to dokładny mnożnik wspólny dla wszystkich $n$, również dla punktów poza samym siodłem. Dla $q'=q$ i (121.3) piszemy $B_a(z,w)$ i definiujemy
$$
 I(z,a)=\int B_a(z,w)\,d\nu .
$$
Dla rzeczywistego stałego $a$ jest to funkcja holomorficzna zespolonego $z$ na $|\Re z|\le B+1$, $|\Im z|\le c_2$ przy stałym małym $c_2>0$. Używamy analitycznych przedłużeń z kart LII, w tym stałej $\ell_{\rm RH}$ z górnej karty. $B$ bez argumentu w granicach prostokąta jest stałą z (121.3). Zmienna $n$ nie podlega zespolonemu przesunięciu.

## 3. Zgodność z ruchomymi drogami

Dopuszczamy też $q'-q=O(1)$ i zmiany $p$ o $O(1)$ oraz $\theta$ o $O(1/q)$ względem (121.3). W opisanym zakresie zmiana parametrów $\theta,L,\lambda$ jest odpowiednio $O(1/T),O(1/T),O(\delta/T+1/q)$. W nowej zmiennej $u'$ obraz starej drogi ma $u'=u+L_b-L'$. Nowy środek $u_{*,n}'$ różni się od starego o $O(1/T)$ przez kartę z (52.6). Tak samo położenie środków w $w'$ przy ustalonych odpowiadających sobie $u,u'$. Wszystko to zachodzi równomiernie także na prostokącie zespolonym.

Dokładniej nowy prostokąt w zmiennych
$$
 t_1'=(u'-u_{*,n}')/(1-i\kappa),\qquad
 t_2'=(w'-w_{\rm new}(y'))/(-1+i)
$$
jest obrazem starego przez $t_j'=t_j+O(1/T)$ z ograniczonymi pochodnymi. Łączymy go liniowo z rzeczywistym prostokątem w nowych współrzędnych. Podcałkowa forma holomorficzna stopnia dwa jest zamknięta. Różnicę całek dają cztery przesuwane boki, równoważnie stosujemy kolejno wzór Cauchy'ego do odcinków w obu zmiennych. Faza po wyłączeniu wartości centralnej jest sumą składnika $R(t_1')^2$ i składnika $q'(t_2')^2$ z holomorficznymi ograniczonymi mnożnikami o częściach rzeczywistych $\le-c_3<0$ na małej karcie. Wynika to z wyeliminowania $w$ przez $w_{\rm new}(y')$, (52.6) i obu kierunków LIII. Przy zespolonym przesunięciu od realnego prostokąta strata w nierówności kwadratowej wynosi najwyżej $O(q/T^2)=O(X)$ przez nierówność dla iloczynu. Na boku co najmniej jeden parametr ma moduł oddzielony od zera, zatem spadek wynosi $\gtrsim R$ po pochłonięciu tej straty. Jakobian i długości kosztują co najwyżej potęgę $q$.

Zastosowanie tej samej argumentacji do modułu na całym przesuniętym prostokącie daje dla wariacji (122.4) razy (122.2) osłonę
$$
 |d_n|\exp(\Re h_n(z,a)+O(X+\log q)).
 \tag{122.5}
$$
Dla rzeczywistych danych po zaokrągleniu używamy ich własnego $h_n$. Na integralnej różnicy dróg mamy silniejszą osłonę $\exp(\Re h_n-c_4 R)$ po usunięciu $d_n$. Działa ona dla dowolnego czynnika holomorficznego o normie do 1 na nieco większym dysku. Nie oznacza małej wariacji różnicy miar na rozłącznych krzywych.

## 4. Powrót do macierzy

Dla rzeczywistych danych i całkowitych rozmiarów LXXIX §2 daje ścisłą stratę poza kartami na stałym zakresie z (44.2). Dla $x_n\le s-h$ na kartach wewnętrznych mamy ubytek $\gtrsim R$ z LXXXV §1 przy małych czasach, przez ścisły wzrost $R_k$ do $\sigma_k$ i zmniejszenie przedziału czasów. Równoważnie najpierw ustalamy bliski zakres $s$, na nim $G_x>0$ jednostajnie, a poza nim stosujemy zapas przy zerowym czasie. Przy $x_n\ge s+h$ zachodzi $n\ge q^{1+\xi}$ z pewnym $\xi>0$. Małe zmiany (121.3) i zaokrąglenia nie naruszają zapasów. Na pozostawionej karcie $\max_n\Re h_n=o(R)$ od góry przez (123.1) poniżej. W szczególności (79.4) obowiązuje. Wycinając z niej (122.1) usuwamy resztę o wariacji $O(e^{-c_5 R})$ z obu spadków i osłon zewnętrznych. Przy z góry ustalonym $h$ można zmniejszyć $h_1,h_2$ i dostosować $c_5$.

W obliczeniu wyznacznika wolno zatem użyć ruchomych prostokątów, a przy ocenie ich na funkcjach holomorficznych wolno wstawić (122.4) z błędem $O(e^{-c_6R})$ w normie funkcjonału. Liczba indeksów jest wielomianowa w $q$ przez $b(v)/v\to s>0$. Dopełnienie ma małą wariację na oryginalnych drogach. Dolna część jest sprzężeniem górnej. [CXXIII](ALFA_CXXIII.md) uzasadnia osłonę $h_n$ bez odwołania do wniosku tego paragrafu.
