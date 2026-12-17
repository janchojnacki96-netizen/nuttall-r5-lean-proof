# Alfa CLXXXV · wspólna droga przed sumowaniem dodatnich współczynników

17 grudnia 2026 · B · [Lemat względny](ALFA_CLXXXIV.md) · [Wzór](ALFA_CLXXV.md) · [Kontrola](check_alfa_clxxxv.py)

**Projekt rozszerzenia.** W (175.1)–(175.2) wolno zastąpić szereg przez
$$
 f=e^{-Y}+\sum_j d_j e^{-\exp(u_j)Y},\qquad
 e^{-C\exp(\gamma u_j)}\le d_j\le C e^{C u_j},\qquad
 0\le\gamma<1/2,\quad C\ge1 .\tag{185.1}
$$
Pozostają $Y=e^{t^k}$, $k_c\le k<1/2$ i (91.5). Używamy $J$ dla rzeczywistej funkcji. Profil można liczyć z kosztami XCIX lub z kosztami zerowymi. Nie jest potrzebna powolna zmienność $d_j$ ani znajomość ich ilorazów. Zależności analityczne pozostają takie jak w CLXXV.

## 1. Które kroki zależały od współczynników

Na każdej grupie z początkiem $u\le T$ moment zerowy z (78.2) jest co najmniej $e^{-C r^\gamma}$. Ponieważ $v_{u/T}\gtrsim 1/T$, wyzerowanie kosztów zmienia profil o najwyżej $O(T^2 r^{\gamma-1})$. To $o(W/T)$. Zatem dodatnia granica profilu i wybór listy pozostają objęte XCIII i XCIX. Przy $M\to0$ nadal $c\to0$. W części zatrzymanej CXIX i CLXXI §1 stosujemy z rzeczywistymi kosztami, dla każdej rozdrobnionej grupy również mamy dolną osłonę z jej pierwszej wagi. Skok zachowuje współczynnik $\le-e^{-1}$ i jednostajny szereg Taylora przez XXXV.

Osłony górne CLXIII i CLXXII sumują wartości bezwzględne z kosztem $O(T)$ w logarytmie na małych iloczynach. Przy dużych działa XXXV. Przy $\lambda<c_{\rm v}$ działa CLVII, przy równości argument CLXVIII §1. Przy $c_{\rm v}<\lambda\le1/2$ w CLXVIII §2 stosujemy dodatnie $d_j L_j$. Już jedna skrajna waga przekracza 2 po stronie dodatniego działania, gdyż $\log d_j\ge-Cr^\gamma=o(N)$ w sensie dolnej osłony. Względne błędy są jednostajne i przy sumie 2 wariacja pozostaje ograniczona po przeskalowaniu. Potrzebna zmiana dotyczy zespolonych siodeł przy skończonym $\lambda>1/2$ lub $\lambda_r\to\infty$.

## 2. Dokładna suma na jednej drodze

Stosujemy $\rho,N,\ell_0,z_*(h)$ z CLXX, teraz $D=T\rho^{2k}$. Indeks 0 lokalnie oznacza pierwszą z usuniętych wag, $A_0=e^{u_0}$, $g_0=\log(A_0Y/N)$ w skali $X$. Wybieramy $\gamma<\xi<1/2$ i listę
$$
 t_j=\frac{r\rho}{D}(A_j/A_0-1),\qquad
 \mathcal I=\{j\text{ usuniety}:t_j\le r^\xi\},\qquad
 P_r(w)=\sum_{j\in\mathcal I}d_j e^{-t_jw}.
$$
Lista jest stała przy zmianie $h,z$. Wszystkie jej wagi mają $u_j\le T$ dla dużych rzędów, ponieważ $T-u_0=D\ell_0^k\to\infty$. Na prawej półpłaszczyźnie $|P_r|\le\exp(O(T))$ i $P_r(1)\ge d_0\ge\exp(-Cr^\gamma)$. W całce dla tej listy mamy **tożsamość**
$$
 \sum_{j\in\mathcal I}d_j\exp(-A_jY)
 =\exp(-A_0Y)\,P_r(w(X)),\qquad
 w(X)=(q/r)D e^{g_0(X)} .\tag{185.2}
$$
Litera $w(X)$ oznacza tylko argument sumy, zmienna konturu to nadal $v/\rho$. Nie rozdzielamy listy przy przesuwaniu prostokąta.

Na pierwiastku $\Re S_0=0$ z CLXX przyjmujemy
$$
 w_r(h)=(q/r)D v_*/g_0'(X_*).
$$
Jest to łuk CLXX podzielony przez $k\ell_0^{k-1}$. Mnożnik nie zależy od $h$ i ma dodatnią skończoną granicę. Stosujemy CLXXXIV na przedziale poziomów wybranym jak w CLXXI albo CLXXIV. Po zaokrągleniu mamy $P_*=P_r(w_r(h))\ne0$. Dla modelu $\mathcal Z_0$ **bez** $d_0$ ustawiamy $|\mathcal Z_0(z_r)P_*|=1$. Jest to możliwe w odległości $r^{\gamma-1+o(1)}$ od pierwiastka przez (184.1), $-\Re S_z\ge T^{-B}$ i $|\log|A||=O(T)$ dla prefaktora CLXX. Dokładniej dla dowolnego małego $\epsilon>0$ wystarczają końce odległe o $r^{\gamma-1+\epsilon}$ i dla wybranego rozwiązania samo równanie daje wskazaną osłonę. Czasy $z_r-y/N$ dla ograniczonego $y$ ją zachowują.

## 3. Względny błąd na oknie

Pion i prostokąt bierzemy dla skrajnej wagi przy aktualnym $z$. W stałym otoczeniu siodła na poziomej drodze piszemy $d'$ na odległość w dwóch rzeczywistych współrzędnych od aktualnego środka. Dla $d'\le T^{-B_1}$, z odpowiednio dużą stałą $B_1$, mamy
$$
 |w(X)-w_r(h)|\le O_{\log}(1)(d'+r^{\gamma-1+o(1)}).
$$
To wynika z $g_0'=O(D)$, $D e^{g_0(X_*)}=O(1)$ i ograniczeń pochodnych siodła. Dobieramy $B_1$ tak, by zmieścić się w dysku CLXXXIV i mieć $T^{-B_1}\le\min(1/D,\tau^2)$ w przypadku rosnącej skali. Z (184.1) względna różnica $P_r(w(X))/P_*-1$ ma moduł najwyżej
$$
 \exp\big(r^{\gamma+o(1)}d'+r^{2\gamma-1+o(1)}\big)-1 .\tag{185.3}
$$
Wybieramy $\max(\gamma,1/3)<a<1/2$. Na $d'\le r^{-a}$ błąd jest $O(r^{-\epsilon_0})$ dla pewnego $\epsilon_0>0$. Reszta sześcienna po pomnożeniu przez $N$ jest $O_{\log}(r^{1-3a})$. Iloraz całki z modułu Gaussa do modułu całki jest wielomianowy w $T$ przez CLXVI lub CLXXIV. Oba błędy są więc względnie małe także po całkowaniu.

Na $r^{-a}\le d'\le T^{-B_1}$ rzeczywisty ubytek jest co najmniej $r(d')^2/T^{B_2}$ dla pewnego $B_2$, przez krzywizny z tych samych notatek. Pochłania (185.3), gdyż $\gamma+a<1$ i $2a<1$. Dalej w przesuniętym prostokącie mamy ubytek $r/T^{B_3}$ po zwiększeniu stałej $B_3$. Jeżeli $\Re e^{g_0}\ge0$, koszt dodatkowej sumy względem $P_*$ jest w logarytmie najwyżej $r^{\gamma+o(1)}+O(T)$. Przy ujemnym cosinusie w CLXXIV §2, w tym na lewym łączniku, mamy $|e^{g_0}|\le C'/D$ przez położenie po lewej. Z (185.2) kosztuje to dodatkowo najwyżej $O(r^\xi)$ w logarytmie. W obu przypadkach zostaje zanik szybszy od każdej potęgi $r^{-1}$. Na nieprzesuniętej osi argument sumy jest dodatni i obowiązują pierwotne osłony.

## 4. Wagi spoza wspólnej listy

Dla wag w stałym małym otoczeniu $\ell_0$ z $t_j>r^\xi$ mamy
$$
 r\rho(\ell_0-\ell_j)\gtrsim r^\xi .
$$
Istotnie $D(\ell_0^k-\ell_j^k)=\log(1+D t_j/(r\rho))$ i wystarczy wstawić dolny koniec. Każdą z nich całkujemy na jej własnej drodze. Z CLXX §1 i CLXXIII ich spadek względem skrajnego siodła w wykładniku to co najmniej $r^\xi/T^{B_4}$, wobec kosztu $r^{\gamma+o(1)}+O(T)$ od $1/P_*$, współczynników i prefaktorów. Wagi dalej mają bezwzględny zapas z CLXVIII albo CLXXIV. Otrzymujemy tylko dwa istotne okna z modelami $P_*m_+$ i sprzężonym. Ich wariacja przy wybranych czasach jest wielomianowa w $T$ przez (185.3) i normowanie. W CLXX §3 zastępujemy $2/5$ przez $a$, co nadal daje zbieżny szereg błędów. W (170.1) wstawiamy $P_*$ i uzyskujemy oba znaki. Pozostałe porównania CLXXV pozostają bez zmian.

**Granica argumentu.** Przy $\gamma=1/2$ nie można wybrać $a$ w §3. W dowodzie używamy dolnej granicy dla $P_r(1)$ i dodatniości w zakresie siodła rzeczywistego. Nie uzasadnia to (175.1) dla dowolnych znaków lub dowolnie małych $d_j$.
