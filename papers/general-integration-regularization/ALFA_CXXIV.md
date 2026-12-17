# Alfa CXXIV · rzeczywiste maksimum i redukcja do jednej masy

17 grudnia 2026 · [Lemat o funkcjonałach](ALFA_CXX.md) · [Odzyskanie współczynnika](ALFA_CXXIII.md) · [Zaokrąglenie](ALFA_CXXV.md)

**Wniosek.** Na krzywej (121.3) istnieją rzeczywiste parametry $a_*,z_*$, przy których górny funkcjonał z (122.4) działa na funkcjach holomorficznych w małym stałym dysku jak jedna masa w $w_0$, z błędem $o(1)$ w normie. Moduł tej masy możemy ustalić na dowolną z góry wybraną wartość $M_q$ ograniczoną i oddzieloną od 0.

## 1. Wybór maksimum

Dla $a=-1$ w całym $[-B,B]$ i dla każdego $a\in[-1,1]$ przy $3B/4\le|z|\le B$ mamy $|I(z,a)|=o(1)$. Z (121.4) ujemny wyraz ma rząd $\delta R$, a (123.1) i (123.4) kosztują w logarytmie $O(X+\log q)=o(\delta R)$. Przez (123.6) przy $a=1$ maksimum przekracza $M_q$. Funkcja $a\mapsto\max_{[-B,B]} |I(z,a)|$ jest ciągła, bo drogi w (122.2) są ustalone. Istnieją więc $a_*\in[-1,1]$ i $|z_*|<3B/4$ z
$$
 |I(z_*,a_*)|=\max_{[-B,B]}|I(z,a_*)|=M_q.
 \tag{124.1}
$$
Na razie rozmiar $p_*=q\lambda_{a_*}(z_*)$ jest rzeczywisty.

## 2. Usunięcie głównego obrotu

Piszemy $B_a(z,w)=\exp(R\phi_a(z,w))$ według dokładnego (122.4) z gałęzią logarytmu prefaktora bliską 0. Mamy na nieco większym dysku w $w$, dla $|\Re z|\le B$, $|\Im z|\le c_2$,
$$
 \partial_z\phi_a(z,w)=b_0(w)+o(1),\qquad
 b_0(w)=-\frac{w(A_0'(w)+1)}{1-\theta_0}
       =-\frac{\sqrt{w^2+4}}{1-\theta_0} .\tag{124.2}
$$
Błąd jest jednostajny, również po jednej pochodnej po $w$ na mniejszym dysku. W tym wzorze $A_0$ jest granicą działania z LII §2 przy $\lambda=1$ i $1/L=0$, a pierwiastek pochodzi z prawej półpłaszczyzny.

Istotnie $T\partial_z\sigma=-1/(1-\theta_0)+o(1)$, $T\partial_z\tau=1/(1-\theta_0)+o(1)$ dla współrzędnych z CXXII §2, bo $\partial_\theta L=O(1)$ i $\partial_\theta T_0/T_0=O(1/T)$. Zmiana samego $A_{\rm new}$ przy ustalonym argumencie wnosi po pomnożeniu pochodnej przez $T$ tylko $O(1/T+\delta)$ przez (121.3) i analityczność w $\lambda,1/L,\theta$. Przy $1/L=0$ i $\lambda=1$ działanie jest niezależne od czasu. Pochodna logarytmu prefaktora podzielona przez $R$ zanika. Pozostają argument $\sigma w$ i wyraz $-\tau w$ z (122.4). To daje (124.2).

W szczególności
$$
 b_0(w_0)=-2i\sinh(v_0)/(1-\theta_0),\qquad
 b_0'(w_0)=-\coth(v_0)/(1-\theta_0).
$$
Pierwsza liczba jest czysto urojona, druga oddzielona od 0. Promień dysku $D$ w CXXII dobieramy tak mały, aby iloraz różnicowy względem $w_0$ był oddzielony od 0. Jest to wybór z parametrów granicznych, przed ustaleniem $h,h_1,h_2$ w (122.1).

## 3. Wariacja dla zespolonych przesunięć

Rozpatrzmy całkę z dowolnym czynnikiem $g(w)$
$$
 \mathcal I_\xi(g)=\frac{e^{-R b_0(w_0)\xi}}{M_q}
                \int g(w)B_{a_*}(z_*+\xi,w)\,d\nu .
$$
Dla rzeczywistych $\xi$ w stałym otoczeniu zera mamy $|\mathcal I_\xi(1)|\le1$ przez (124.1). Dla zespolonych $\xi$ w małym stałym dysku pokażemy osłonę wariacji $\le\exp(o(R))$. Nie wystarcza tu dowolna stała w wykładniku przed $R$.

W działaniu centralnym z CXXIII mamy
$$
 R^{-1}\partial_z h_N(z,a_*)=b_0(w_0)+o(1).
$$
Można to sprawdzić, różniczkując (122.4) w punkcie siodłowym w starych współrzędnych. Pochodne tego punktu wypadają przez stacjonarność w obu zmiennych, koszt $N\ell(\log N)$ jest stały, a prefaktor z (122.4) daje $o(1)$ po podzieleniu. Punkt $w$ w tych współrzędnych to $w_0+o(1)$, bo $x_N\to s$ i przesunięcie parametrów zanika. Zgodność potwierdza też pochodna fazy z (81.2). Całkując od $z_*$ i używając (121.4) przy $z_*$ rzeczywistym, otrzymujemy
$$
 \Re\{h_N(z_*+\xi,a_*)-R b_0(w_0)\xi\}=o(R).
$$
Z (123.1), (122.5), $X=o(R)$ i wielomianowej liczby indeksów wynika żądana osłona, tym razem na faktycznie nieruchomych prostokątach. Nie wnioskujemy o wariacji z osłony samej sumy.

## 4. Wynik w normie

W (120.1) używamy fazy $\phi_{a_*}(z_*+\xi,w)-b_0(w_0)\xi$ i miary $\nu/M_q$. Warunek na pochodną jest z (124.2). Dostajemy, dla $I_*=I(z_*,a_*)$,
$$
 \boxed{\int g(w) B_{a_*}(z_*,w)\,d\nu
       =I_* g(w_0)+o(1)\|g\|_{\infty,D},\qquad |I_*|=M_q .}\tag{124.3}
$$
Współrzędna $w$ jest nadal bazowa. Zmiana argumentu i mnożenie przez jednostajnie ograniczoną funkcję holomorficzną są dozwolone przy zachowaniu zapasu na dyskach. [CXXV](ALFA_CXXV.md) wykorzystuje tę właśnie swobodę. Wariacja bezwzględna rzeczywistej miary w (124.3) może być nieograniczona.
