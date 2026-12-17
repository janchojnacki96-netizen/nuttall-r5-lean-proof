# Alfa CLXVIII · wiele dodatnich wag w warstwie końcowej

17 grudnia 2026 · B · [Jedna waga](ALFA_CLXVII.md) · [Test](check_alfa_clvi.py)

**Projekt rozszerzenia.** Niech $f=e^{-Y}+\sum_j e^{-\exp(u_j)Y}$, $Y=\exp(t^k)$, $k_c\le k<1/2$, z rosnącymi $u_j>0$ spełniającymi (91.5). Używamy stałych grup XCIX. Na badanych rzędach przyjmujemy dla pewnego stałego $d<1$ i $\epsilon>0$ warunki
$$
 M_d(r)\le(1-\epsilon)/W,\qquad
 \lambda_r=\max_{j\ {\rm w\ usunietych\ grupach}}\lambda_j\to\lambda\in(0,\infty),
 \qquad \lambda_j=\frac{(1-u_j/T)_+^{1/k}}{b^2},\quad b=s_J .
$$
Usunięte grupy to wszystkie z początkiem powyżej $dT$. W maksimum używamy **pojedynczych** wag. Dla $0<\lambda\le1/2$ nie wymagamy odstępów w warstwie. Przy $\lambda>1/2$ wystarczy, by dla pewnych $\eta_r\downarrow0$, $K_r\to\infty$ każda usuwana waga spełniała
$$
 r b(\lambda_r-\lambda_j)\le\eta_r
 \quad\text{albo}\quad
 r b(\lambda_r-\lambda_j)\ge K_r T .\tag{168.1}
$$
Wtedy
$$
 W^2(E_r-J)\longrightarrow\max(0,\Psi(\lambda)).\tag{168.2}
$$
Uzyskujemy też (142.1) dla $\lambda<c_{\rm v}$. Hipoteza (168.1) dopuszcza dowolną liczbę prawie nierozróżnialnych wag u góry. Nie obejmuje wszystkich konfiguracji faz.

## 1. Osłony wspólne

Górna granica wynika z CLXIII przy każdej $\lambda'>\lambda$, gdyż największe $Z$ grupy występuje na początku. Dla $\lambda<c_{\rm v}$ działa CLVII. Przy $\lambda=c_{\rm v}$ w CLXV §3 wszystkie usunięte wagi szacujemy na wspólnym pionie z CLXIII. Przy $z\in[\gamma,3\gamma]$ w zakresie $A_jY\le rT^4$ mamy $X\le\lambda_r-z+o(1)$, więc koszt po podzieleniu przez $2N$ jest najwyżej $\Psi(c_{\rm v}-z)+\gamma+o(1)$ z zapasem jak tam. Wagi z większym iloczynem obsługujemy przez CLVI. Skok zatrzymanej części ma $\beta_r\le-e^{-1}$ i jednostajny szereg Taylora przez XXXV. Zatrzymane karty mają zapas $\gtrsim\epsilon/W$ przy każdym stałym $h$ przez założenie o $M_d$ i CXIX. To wystarcza w całym argumencie CLXV §3.

Przy $h>0$ zachowujemy tę samą osłonę kart i zanik skoku co w CLXV §2. Wagi z $u_j>T$ liczymy zbiorczo. Przy małym iloczynie $\theta>0$ w rozważanych oknach wyklucza je przez $T b^{2k}\gg W$, a przy dużym działa CLVI. Pozostałych jest $r^{o(1)}$. Wagi, dla których $\lambda_j\le\lambda_r-\delta$ przy małym stałym $\delta>0$, można odrzucić na wspólnym pionie na dostatecznie małym otoczeniu czasu $z_0$ określonego przez $\Psi(\lambda-z_0)=h$. Istotnie w CLXIII §2 stosujemy $X\le\lambda_r-\delta-z+o(1)$, z $\lambda-\delta-z_0>0$. Koszt jest ujemny z zapasem przez ścisły wzrost $\Psi$. Dla bliższych wag stosujemy CLXIV lub CLXVI z $\lambda_j$ zamiast $\lambda$. Wszystkie reszty są jednostajne na małych zwartych otoczeniach parametrów, co wynika też przez wybór podciągu z granicą $\lambda_j$.

## 2. Strona rzeczywista

Przy $c_{\rm v}<\lambda\le1/2$ wybieramy $0<h<\Psi(\lambda)$ i małe okno wokół $z_0$ jak wyżej. W nim wszystkie bliskie wagi mają $\lambda_j-z$ we wspólnym zwartym podprzedziale $(0,1/2)$. Sumujemy **dodatnie** liczby $L_j$ z (164.3) po tej stałej dla danego rzędu liście. Na prawym końcu okna suma jest wykładniczo mała, na lewym już jeden największy składnik przekracza 2. Wybieramy $z_r$ z sumą 2. Z (164.4) i liczności wynika $z_r\to z_0$. Ponadto dla każdego stałego $\delta'>0$ łączna masa wag z $\lambda_j\le\lambda_r-\delta'$ jest tam wykładniczo mała. Dla pozostałych po wysłaniu $\delta'\downarrow0$ wszystkie istotne środki w zmiennej $v$ zbiegają do $a(\lambda-z_0)$. Potrzebna jest tu kontrola szeregu Fredholma bez założenia o tempie tej zbieżności.

Na wspólnym zwartym otoczeniu tych środków
$$
 b^{-2}K_q(v/b,v'/b)\longrightarrow -1/(vv')
$$
jednostajnie również na przekątnej. Istotnie $g(w)=\tfrac14\log((w-A)/(w-\bar A))=-i\Im A/(2w)+O(w^{-2})$ w (20.3), $\Im A\to2$, a iloraz różnicowy kontrolujemy przez analityczność w $1/w$. Czynniki $\mathcal D$ dążą do 1 i błąd (101.2) pozostaje mały po podzieleniu przez $b^2$. Przenosimy $b^2$ do miary, która ma ograniczoną wariację przez (164.3) i $\kappa\asymp b^2$. Wtedy wszystkie minory lokalne stopnia $\ge2$ zbiegają do zera przez graniczne jądro rzędu jeden. Sumowanie jest jednostajne przez $j^{j/2}C^j/j!$ jak w CXXVI. Punkty zewnętrzne po przeskalowaniu mają osłonę wielomianową w $T$ dla jądra i zanik szybszy od każdej potęgi $q^{-1}$ dla wariacji. Wkład liniowy to $-2+o(1)$ przez parzystość $p$. Porównujemy z prawym końcem jak w CLXV. Ten argument dopuszcza zlewanie się dowolnie wielu maksimów.

## 3. Strona zespolona

Przy $\lambda>1/2$ wybieramy $\Psi(1/2)<h<\Psi(\lambda)$. Zmieniając położenie pojedynczej wagi traktujemy $\ell_j=\lambda_j$ jako parametr rzeczywisty w małym otoczeniu $\lambda$. W (166.1) podstawiamy $u_j=T-D\ell_j^k$, $D=T b^{2k}$. Zatem przez stacjonarność
$$
 \partial_{\ell_j} S_{*,j}
 =Dk\ell_j^{k-1}e^{g(X_*)}
 =Dk\ell_j^{k-1}v_*/g'(X_*)=v_+(\ell_j-z)+o(1).
$$
Część rzeczywista jest oddzielona od zera od dołu, a moduł ograniczony. Prefaktory (166.3) z przekątną jądra po usunięciu wspólnych potęg mają jednostajne niezerowe granice ciągłe w obu parametrach. Stąd dla pierwszej grupy w (168.1) iloraz każdego zespolonego $Z_j$ i $Z_{\max}$ pierwszej wagi to $1+o(1)$ jednostajnie. Dla drugiej grupy w tym otoczeniu moduł ilorazu wynosi najwyżej $C\exp(-c K_r T)$. Liczność nie wyczerpuje tego zapasu.

Niech $n_r$ będzie liczbą wag pierwszej grupy. W CLXVII §1 wybieramy czas przez $n_r|Z_{\max}|=1$. Zmiana w logarytmie wynosi $o(T)$, więc czas w skali $z$ nadal zbiega do $z_0$. W (167.2) ten sam czynnik $n_r$ stoi po obu stronach. W obu wybranych czasach zachowujemy ograniczoną sumę modułów $Z_j$, zatem po przeskalowaniu jak w §2 całkowita wariacja jest ograniczona. Graniczne jądro $-1/(vv')$ działa również na sumie obu sprzężonych kart, włącznie z parami mieszanymi. Pozostaje $1+2\Re(n_r Z_{\max})+o(1)$, co daje przeciwne znaki. Kończymy jak w CLXVII.

**Przykład.** W każdym bloku CXIX z początkiem $u_i$ wstawmy $i$ wag z logarytmami $u_i+j\exp(-3u_i)$ dla $0\le j<i$. Mamy (91.5). Na ciągach CLVIII §2, również z dowolnym ustalonym $\lambda>0$ w przepisie na $h_i$, rozrzut $\lambda_j$ w bieżącym bloku jest najwyżej $i\exp(-3u_i)$ razy potęga $T$, więc spełnia pierwszą alternatywę (168.1). Wcześniejsze bloki spełniają warunek na $M_d$. Jest to przykład z nieograniczoną liczbą wag w jednym oknie.
