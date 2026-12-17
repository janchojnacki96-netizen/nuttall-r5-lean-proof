# Alfa CXXIII · odzyskanie jednego współczynnika przez zespoloną zmianę czasu

17 grudnia 2026 · [Parametry](ALFA_CXXI.md) · [Całka](ALFA_CXXII.md) · [Test](check_alfa_cxxiii.py)

**Cel.** Dla $a=1$ w (121.3) pokażemy, że w środkowej części rzeczywistego odcinka $|I(z,1)|$ przekracza każdą ustaloną stałą. Możliwość zaniku (117.1) zostaje zachowana. Zmieniamy wysokość wykładnika o rząd $\delta R$, a w oszacowaniu od dołu pozwalamy na stratę wykładniczą w skali $X=o(\delta R)$.

## 1. Osłony w cienkim prostokącie zespolonym

Na karcie $|x_n-s|\le h$, przy $|\Re z|\le B+1$ i $|\Im z|\le c_2$ dla małego stałego $c_2$, mamy
$$
 \max_n \Re(h_n(z,a)-h_N(z,a))\le C X .\tag{123.1}
$$
Na rzeczywistej osi $\Re h_N=O(\delta R)$ z (121.4). Dla zespolonych $z$ trzeba zachować $h_N$ jako wspólny wykładnik.

Uzasadniamy (123.1) i potrzebne pochodne. Niech $\mathcal P(x,z)=qF_*(x,C(z),\theta(z))$, gdzie $a$ jest ustalone. Z (79.2), (95.1) i $G_x>0$ mamy na nieco większej karcie dla rzeczywistego $z$
$$
 c_1R\le\Re\mathcal P_x\le C_1R,\quad
 |\Re\mathcal P_{xx}|\le C_1R,\quad
 \partial_z\mathcal P_x/R=i\Phi_{x\theta}(x,\theta_0)+o(1).
 \tag{123.2}
$$
Ostatni wzór zachodzi też na zespolonym prostokącie. Istotnie $\partial_z\theta=1/T$, $\partial_z\lambda=O(\delta/T)$, a granica części urojonej $F_{*,x}$ przy $\lambda=1$ jest niezależna od $C$. Lokalne funkcje $F_*$ są analityczne w $\lambda,1/L,\theta,x$ z ograniczonymi pochodnymi na stałej karcie przez konstrukcję LII. Zmiana $L$ uwzględnia $\partial_\theta L=O(1)$. Stąd $\partial_z^j\partial_x^l\mathcal P=O_{j,l}(R)$ przy $j=1,2$ i $l=1,2$, z $\partial_z^2\mathcal P_x=o(R)$. Przechodząc w (123.2) o $c_2$ w pionie, zachowujemy pierwsze dwie osłony z ewentualną zmianą stałych.

Właściwy koszt $n\ell(\log n)$ nie zależy od $z$. Przy $x_n'=b'(\log n)/(T n)$ pierwsza pochodna części rzeczywistej działania przed kosztem jest między dodatnimi stałymi razy $X/n$. Dla $n<N$ wystarczy więc odjąć koszt w $N$, który jest $O(X)$. Dla $n>N$ mamy osłonę z góry $O(X)+C X\log(n/N)-l_0 n$, o maksimum $O(X)$. To daje (123.1). Dalsze różniczkowanie dla $n\asymp N$ daje
$$
 |\partial_n^2 h_n|=O(T/N),\qquad
 |\partial_z^j\partial_n^2 h_n|=O(1/N)\quad(j=1,2),\qquad
 \Re\partial_n^2 h_n\le-c_3/N .\tag{123.3}
$$
Ostatni znak korzysta z $x_n''=(b''-b')/(Tn^2)$, $\Re\mathcal P_{xx}(x_n')^2=O(X/(Tn^2))$ i $\partial_n^2(n\ell(\log n))=o(1/n)$. W (123.3) można wziąć dowolny stały zakres $0<c_4\le n/N\le C_4$ z własnymi stałymi.

## 2. Dokładne masy z analitycznymi mnożnikami

Na tym prostokącie mamy dokładnie
$$
 I(z,a)=q^{-1/2}\sum_{|x_n-s|\le h} d_n A_n(z,a)e^{h_n(z,a)} .
 \tag{123.4}
$$
Definiujemy $A_n$ przez pojedynczą całkę z (122.2)–(122.4) bez $d_n$, po wyłączeniu wskazanych czynników. Również przy $d_n=0$ używamy tej definicji. Współczynniki są holomorficzne, ograniczone i oddzielone w module od 0, z ograniczonymi dwiema pochodnymi po $z$ na mniejszym prostokącie. Dla każdego ustalonego $j$ mamy jednostajnie $A_{N+j}/A_N\to1$.

Rzeczywiście po zmianie dróg z CXXII §3 błąd po wyłączeniu $e^{h_n}$ jest $O(e^{-c_5R})$. Na ruchomej karcie całkujemy w zmiennych $\sqrt{q\varepsilon_b}\,t_1'$ i $\sqrt q\,t_2'$. Z obu spadków dostajemy całkowalną majorantę Gaussa, ponieważ części rzeczywiste znormalizowanych form kwadratowych pozostają ściśle ujemne przy opisanym ruchu zespolonym. Trzecie pochodne po wyłączeniu $q\varepsilon_b$ w pierwszej i $q$ w drugiej zmiennej są ograniczone. Wystarcza rozwinięcie na każdym stałym oknie i następnie powiększenie okna. Jakobian zawiera $dy'/du'=\varepsilon'(Z^{1-k}+o(1))$ z $Z=(1-x_n T/L')^{1/k}$, obie stałe kierunkowe i niezerowy czynnik z (122.2) przy nowych parametrach. Stąd po wyłączeniu $q^{-1/2}$ dostajemy iloczyn ciągłego niezerowego czynnika i dwóch niezerowych całek Gaussa z błędem $o(1)$ jednostajnym na karcie. To uzasadnia osłony modułu i ilorazu. Pochodne wynikają z osłony na większym prostokącie przez Cauchy'ego. Nie różniczkujemy samego $o(1)$ na rzeczywistej osi.

## 3. Zespolona krzywa, na której znika liniowa zmiana modułu

Ustalamy $a=1$. Niech $\omega_0$ będzie częścią urojoną $\partial_n h_N$ w punkcie bazowym **przed** podniesieniem poziomu. Część rzeczywista tej pochodnej była 0 przez (109.5). Kładziemy
$$
 D(z)=\left.\partial_n h_n(z,1)\right|_{n=N},\qquad
 \gamma=\frac{X b'(\log N)}{N}\Phi_{x\theta}(x_N,\theta_0).
$$
Z (123.2) i (121.3) mamy
$$
 D(0)=i\omega_0+O(\delta),\qquad D'(z)=i\gamma+o(1),\qquad
 0<c_6\le|\gamma|\le C_6 .
$$
Istotny jest wzór $\Phi_{x\theta}=\Phi_x l^2/(1-\theta)$ z (95.1), przy $\Phi_x\ne0$. Stałe w osłonie $\gamma$ są ustalone przed wyborem $B$. Wybieramy $B$ tak duże, by $2\pi/c_6<B/8$. Dla każdego $|\xi|\le 2\pi$ istnieje gładka krzywa
$$
 D(z(\xi))=i(\omega_0+\xi),\qquad
 z(\xi)=\xi/\gamma+o(1),\qquad
 |z'|+|z''|=O(1).\tag{123.5}
$$
Istotnie na małym dysku wokół $\xi/\gamma$ odejmujemy funkcję liniową. Reszta jest jednostajnie $o(1)$ z pochodną $o(1)$ przez całkowanie od 0, więc odwzorowanie po przeniesieniu jej na prawą stronę jest kontrakcją. Rozwiązania są zgodne na nakładających się otoczeniach przez ten sam argument. Różniczkowanie daje osłony. W szczególności $|\Im z(\xi)|=o(1)$. Parametry zespolone są użyte tylko do oszacowania funkcji holomorficznej.

## 4. Odzyskanie $d_N$

Na tej krzywej dzielimy (123.4) przez $q^{-1/2} A_N e^{h_N}$. Dostajemy dokładnie
$$
 S(\xi)=\sum_j d_{N+j}e^{ij(\omega_0+\xi)}a_j(\xi),\qquad
 a_j=\frac{A_{N+j}}{A_N}
   \exp(h_{N+j}-h_N-ij(\omega_0+\xi)).
$$
Dla $|j|\le N/2$ z (123.3) i (123.5), po całkowaniu drugiej pochodnej z wagą trójkątną,
$$
 |\partial_\xi^l a_j|\le C(1+j^2/N)^2 e^{-c_7 j^2/N}\quad(0\le l\le2),
 \qquad a_j\to1\quad(j\ \text{ustalone}).
$$
Zerowanie obu liniowych reszt po różniczkowaniu jest dokładne. Dla pozostałych indeksów na karcie mamy łącznie $o(1)$ w module sumy. Wystarczy (123.3) na $[c_4N,C_4N]$, następnie znak $\Re\partial_n h_n$ z osłony przez $X/n$ przed odjęciem $\ell+\ell'$ przy małym $c_4$ i dużym $C_4$. Strata jest co najmniej $c_8N$, a liczba indeksów jest wielomianowa w $q$.

Weźmy gładką nieujemną funkcję $\chi$ o nośniku zwartym w $(-2\pi,2\pi)$ z $\sum_{l\in\mathbb Z}\chi(\xi+2\pi l)=1/(2\pi)$. Wystarczy wygładzić jednostajną gęstość na $[-\pi,\pi]$ przez splot z gładką jednostkową masą o małym nośniku. Mamy $\int\chi e^{ij\xi}=\mathbf1_{j=0}$. Po dwóch całkowaniach przez części wkłady są ograniczone przez $C/(1+j^2)$ na środkowym zakresie. Dla każdego ustalonego $j$ możemy usunąć $a_j$ z błędem $o(1)$ niezależnie od $\omega_0,d_{N+j}$. Zatem
$$
 \int\chi(\xi)S(\xi)\,d\xi=d_N+o(1).
$$
Istnieje punkt krzywej, w którym $|S|\ge d_*/2$. Nie używamy granicy korelacji ani rozkładu znaków.

## 5. Powrót do czasu rzeczywistego

Funkcja $U(z)=\sqrt q I(z,1)e^{-h_N(z,1)}/A_N(z,1)$ jest holomorficzna i przez (123.1)–(123.4) ma moduł $\le\exp(C X)$ na mniejszym prostokącie. Przy $|\Re z|\le B/4$ krzywa z (123.5) jest położona w odległości $o(1)$ od osi, a w pewnym jej punkcie mamy $|U|\ge d_*/2$. Stąd dla pewnego rzeczywistego $|z|\le B/4$ mamy $|U(z)|\ge e^{-X}$ dla wszystkich dużych $q$. Inaczej na średnicy stałego półdysku wokół rzutu tego punktu mielibyśmy $\log|U|\le-X$, a na łuku $\le C X$. Jego promień dobieramy mniejszy od $B/8$ i od zapasu zespolonego. Majoranta z CXX §2 w punkcie krzywej wynosiłaby $-X+o(X)$. To przeczy dolnej granicy w tym punkcie.

Wreszcie (121.4) w tym zakresie daje $\Re h_N\ge c_9\delta R$. Ponieważ $X+\log q=o(\delta R)$,
$$
 \max_{z\in[-B/4,B/4]}|I(z,1)|\longrightarrow\infty .
 \tag{123.6}
$$
Przez cały argument pracowaliśmy z dokładną sumą lokalną. Przybliżenie pojedynczych mas było potrzebne do regularności współczynników, nie do obliczania małej różnicy dużych liczb na osi.
