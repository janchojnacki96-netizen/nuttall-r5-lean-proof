# Alfa CCXIX · rozdzielenie progów przed przejściem do granicy

17 grudnia 2026 · [B4](PLAN_ABC_PO_CXCVIII.md) · [Przeszkoda](ALFA_CCXI.md) · [Dwie zmienne](ALFA_CLXVI.md) · [Faza](ALFA_CCXX.md)

**Wynik lokalny.** Przy ograniczonej $\lambda_r$ w CCXI i wejściach skalarnych CCXII można wybrać na liście skończonej przedział z jednym zwycięzcą oddalonym od połączenia siodeł o co najmniej $r^{-o(1)}$ w zmiennej rozszczepienia. Obejmuje to obwiednię z CCXI §4 i ciągły remis ze skokiem. Nie wynika stąd dolna granica przez sam obrót (167.2). Dodatkowy argument dla fazy jest w CCXX.

## 1. Które kontakty mogą pozostać

Bierzemy podciąg i funkcję $G$ z CCXI §2. Pracujemy w przypadku stałego zapasu nad $M_d$ z CCXII §3. Wystarczy dowolnie małe stałe $z_0>0$ i bliskie poziomy $h_0=G(z_0)/2$. Obcięcie do $\ell-z\ge\epsilon$, $\delta\le C$ jest lokalnie jednostajne. Na tym zakresie wszystkie istotne funkcje mają ograniczoną pierwszą pochodną, także przy $1/2$. Zatem $G$ jest lokalnie lipschitzowska. Wybieramy punkt różniczkowalności. Każda aktywna funkcja dotyka $G$ od dołu i ma tę samą pochodną. Przez ścisły spadek $2\Psi'$ istnieje najwyżej jedna aktywna para $(\ell_0,\delta_0)$.

Jeśli jest również aktywny skok, to $2\Psi'(\ell_0-z_0)=v_{z_0}<1$. Wtedy $\ell_0-z_0=1/v_{z_0}>1$. Remis ze skokiem i połączenie siodeł są zatem oddzielone. Przy samym skoku albo pojedynczej aktywnej parze poza połączeniem wystarcza CCXII. Przy połączeniu mamy $\ell_0-z_0=1/2$ i ścisłą stratę skoku. Zachowujemy prostokąt wokół pary, przedział wokół $z_0$ i przedział poziomów wokół $h_0$. Najpierw wybieramy kartę z poniższymi własnościami, potem mniejszy prostokąt, na koniec dostatecznie krótki stały przedział czasów. Poza prostokątem jest stała strata na poziomie obwiedni, przez zwartość i CCXII §§1–3. Odpowiadające temu prostokątowi dokładne progi istnieją na całym przedziale. Maksimum z nich i ewentualnego skoku jest bliskie $h_0$ przez zbieżność wysokości, więc strata poza prostokątem zostaje zachowana. Dodatkowe części o tej samej granicznej pozycji i wyższym koszcie nie podnoszą obwiedni.

## 2. Najpierw eliminacja drugiej zmiennej

Stosujemy $p=r$, $q=r+r(J+h/W^2)/(kT)$ rzeczywiste, $b=1-r/q_J$, $N=qb$, $\theta=b^2z$, $D=T b^{2k}$, $u=T-D\ell^k$, $m=\ell-z$. W tym tekście $m$ jest współrzędną lokalną. Niech $F,g,S$ będą dokładnie z CLXIV §1 i CLXVI, z $u$ zamiast $u_i$. W szczególności $g$ zawiera $u-\log N$. **Nie rozwiązujemy obu równań naraz** przy $v=2$.

Na małym stałym dysku wokół 2 drugie równanie (166.1)
$$
 (g(X)+\log g'(X)-\log v)/D=0
$$
wyznacza $X=X(v)$ rzeczywiste dla rzeczywistego $v$, holomorficzne na wspólnym otoczeniu. Pochodna lewej strony po $X$ dąży do $k(z+X)^{k-1}$, $X(v)=m+o(1)$, $X_v=1/[v(g'+g''/g')]=O(1/D)$. Wszystko to zachodzi z dowolną stałą liczbą pochodnych na mniejszych dyskach. Używamy $D/W\to\infty$ oraz analityczności parametrów w (36.3) po zespoleniu rzeczywistych współczynników. Zatem
$$
 H(v)=\frac qr S(v,X(v))\ \longrightarrow\
 H_0(v)=2(1-h)-2\log v-2/v+vm . \tag{219.1}
$$
W środkowym punkcie $H_0'''(2)=1/4$, $H_0''''(2)=-3/4$. Istnieje jedyne pobliskie $a$ z $H''(a)=0$. Współrzędne
$$
 t=H'(a),\qquad w=(v-a)\sqrt{\frac{H'(v)-t}{(v-a)^2}}
$$
mają $t\to m-1/2$, dodatnią pochodną $w_v(a)$ i $H'=t+w^2$. Dla $t\le0$ wybieramy $w_*=\sqrt{-t}$, dla $t>0$ wybieramy $w_*=i\sqrt t$ i sprzężenie. Niech $v_*=v(w_*)$, $P=\Re H(v_*)$.

Niech $P_c$ oznacza średnią wartości w dwóch pierwiastkach, również po stronie rzeczywistej. Jest analityczna w parametrach przez szereg parzysty w $w_*$. Jej granicą jest $2+\log(m/2)-2h$ po obu stronach, najpierw przez obliczenie po stronie pary sprzężonej i dalej przez analityczność. Mamy
$$
 P=P_c-\kappa(-t)_+^{3/2},\qquad
 \kappa>c_0>0 .\tag{219.2}
$$
Rzeczywiście połowa różnicy wartości to połowa całki z $(t+w^2)v_w(w)$ między przeciwnymi pierwiastkami. Dla $t<0$ daje $-(-t)^{3/2}(2v_w(0)/3+O(|t|))$ z analitycznym nawiasem. Dla $t>0$ różnica jest urojona. Stąd $P$ jest klasy $C^1$ i zbiega w tej klasie do $2\Psi(m)-2h$.

## 3. Znaki nachyleń

Dla dokładnej części o cenie $\delta_i=D'_i/(rb)$ kładziemy $P(\ell_i,z,h_i(z))=\delta_i$. Mamy $P_h$ i $P_z$ ujemne, oddalone od 0, zatem $h_i'=L(\ell_i,z,h_i)$, gdzie $L=-P_z/P_h<0$. Ich moduły są ograniczone z góry i od dołu. Po skróceniu karty
$$
 \frac{d}{dz} t(\ell_i,z,h_i(z))\le-1/2,\qquad
 L_\ell\ge c_1,\qquad |L_h|\le C(1+|t|^{-1/2})\quad(t\ne0).\tag{219.3}
$$
Pierwsze wynika z $t_z\to-1,t_h\to0$. Na stronie zespolonej $L_\ell\to 1/(2m^2)$. Na rzeczywistej część osobliwa $P_{ij}$ to $-3\kappa t_i t_j/(4\sqrt{-t})$ z resztą ograniczoną, dla indeksów pochodnych $i,j$. W $L_\ell=-(P_{z\ell}+L P_{h\ell})/P_h$ daje to dodatni składnik $\gtrsim 1/\sqrt{-t}$ przez $t_\ell\to1$. To dowodzi (219.3). Porównanie różnych $\ell$ przy tym samym $z,h$ przechodzi przez $t=0$ przez ciągłość i monotoniczność $t$ po $\ell$.

W karcie remisu ze skokiem stosujemy zwykłe (190.2), bez zmiennej $t$. Mamy $L_\ell\ge c_1$, $L_h=O(1)$ i $h_i''\to-1/(2m^2)$. Dla skoku wyznaczamy $h_J(z)$ przez wyzerowanie dokładnego maksimum
$$
 \max_v\frac q{rb}\left(D_\theta(v/b)-(v/b)\theta/(1-\theta)\right)
$$
na karcie CLXV §3. Jednostajna lokalizacja i ujemna krzywizna w $v$ dają $h_J\to G_0/2$ z dwiema pochodnymi, stąd $h_J''\ge c_2>0$. Prefaktor skoku zostawiamy do wyboru rzeczywistego czasu.

## 4. Usuwanie krótkich przedziałów

Dzielimy grupy jak w CCXII §1. Niech $n$ oznacza liczbę części w prostokącie i $B=T+n=r^{o(1)}$ przez (91.5). W karcie połączenia usuwamy $|t(\ell_i,z,h_i(z))|\le B^{-4}$ dla wszystkich $i$. Koszt długości to $O(n B^{-4})$, liczba pozostałych odcinków $O(n+1)$. Na każdym z nich usuwamy dla wszystkich par
$$
 |h_i-h_j|\le B^{-10}|\ell_i-\ell_j|.
$$
Pozycje po podziale są różne. W tym pasie pochodna różnicy ma znak $\ell_i-\ell_j$ i moduł co najmniej $c_1|\ell_i-\ell_j|/2$. Porównujemy najpierw $L$ przy jednym $h$, potem zmieniamy tylko $h$ przy jednym końcu. Ten drugi koszt wynosi $O(B^2|h_i-h_j|)$, bo na krótkim odcinku w $h$ zostaje $|t|\ge B^{-4}/2$. Zatem pas ma długość $O(B^{-10})$ i nie można wejść do niego drugi raz na tym samym odcinku. Przy remisie ze skokiem usuwamy też $|h_i-h_J|\le B^{-10}$. Każdy taki zbiór ma najwyżej dwie części długości łącznej $O(B^{-5})$ przez dolną granicę drugiej pochodnej różnicy $h_J-h_i$ (oddzielamy $|(h_J-h_i)'|\le B^{-5}$).

Łącznie znika $o(1)$ długości, a liczba przedziałów pozostaje $O((n+1)^3)$. Na jednym o długości $\ge r^{-o(1)}$ zwycięzca jest stały. Jeśli jest grupą, odwracamy jej próg. W środku obrazu mieści się $|h-h_c|\le2r^{-1/5}$. Przy $z=z_*(h)$ oraz $|u_i-u_*|>r^{-7/8}$ strata w wykładniku to co najmniej
$$
 c\,rb\, B^{-10}|\ell_i-\ell_*|
 \ \gtrsim\ (rb/D) B^{-10}r^{-7/8}
 = r^{1/8-o(1)}.\tag{219.4}
$$
Zapas między skokiem a grupą wynosi co najmniej $r^{1-o(1)}$ w wykładniku. Na drodze przegranej grupy przy poziomie zwycięzcy może się zdarzyć $t=0$. Stosujemy tylko górne oszacowanie z CCXX §1. W przypadku bliskiej pozycji $|u_i-u_*|\le r^{-7/8}$ zmiana $t$ przy **wspólnych** $h,z$ jest $O(r^{-7/8}/D)$, więc pozostaje właściwa gałąź zwycięzcy.

W przykładzie CCXI §4 każde graniczne $z$ daje $m=1/2$. Powyższy dobór działa, ponieważ usuwamy małe otoczenia skończenie wielu dokładnych kontaktów osobno dla każdego $r$. Nie potrzeba oszacowania szybkości zbieżności zbioru par.
