# Alfa CXX · od masy do całek z dowolnym czynnikiem analitycznym

17 grudnia 2026 · [Punkty 2 i 8](STATUS.md#kolejnosc) · [Przeszkoda](ALFA_CXVII.md) · [Zastosowanie](ALFA_CXXIV.md) · [Test](check_alfa_cxx.py)

**Problem.** Nawet ograniczony moduł sumy w jednym punkcie nie kontroluje całki z jądrem, jeśli suma modułów jest ogromna. Użyjemy rzeczywistego maksimum **dokładnej** całki na odcinku. Poniższy lemat nie wymaga analizy siodłowej.

## 1. Lemat o rodzinie funkcjonałów

Niech $R\to\infty$, $D$ będzie dyskiem o środku $w_0$ i stałym promieniu $d>0$, $z$ należeć do stałego dysku o środku 0. Rozważmy
$$
 I_z(g)=\int_D g(w)\exp(R\phi(z,w))\,d\nu(w),\qquad f(z)=I_z(1)
$$
z miarą zespoloną zależną od $R$, niezależną od $z$. Wystarczy też miara na przestrzeni parametrów z wyróżnioną współrzędną $w\in D$. Przyjmujemy holomorficzność fazy na nieco większym obszarze i następujące warunki na stałym otoczeniu zera.

- Wariacja z wykładnikiem jest $\le\exp(o(R))$ jednostajnie również dla zespolonych $z$.
- $|f(z)|\le1$ na rzeczywistym odcinku wokół zera stałej długości po obu stronach.
- $b(z,w)=\partial_z\phi(z,w)$ spełnia $b(z,w_0)=o(1)$ również dla zespolonych $z$. Iloraz $(b(z,w)-b(z,w_0))/(w-w_0)$ jest oddzielony w module od zera przez stałą dodatnią na całym iloczynie, z wartością usuwalną na przekątnej.

Wtedy dla ograniczonych funkcji holomorficznych na $D$
$$
 \boxed{ I_0(g)=g(w_0) I_0(1)+o(1)\|g\|_{\infty,D}. }\tag{120.1}
$$
Wniosek jest jednostajny, nie wymaga ograniczenia wariacji przez potęgę $R$ i zachodzi także przy $f(0)=0$.

## 2. Kontrola skalarna blisko odcinka

W mniejszym dysku mamy
$$
 |f(z)|\le\exp(\epsilon_R R|\Im z|),\qquad\epsilon_R\to0.\tag{120.2}
$$
Dla dowodu w górnym półdysku o promieniu $a$ zawartym w danych stosujemy do $\log|f|$ harmoniczną majorantę $o(R)$ razy
$$
 \frac2\pi\arg\frac{a+z}{a-z}.
$$
Funkcja wynosi 0 na średnicy i 1 na półokręgu. W końcach wystarcza ciągłość $f$ i $|f(\pm a)|\le1$. W promieniu $a/2$ wyrażenie jest $O(|\Im z|)$, co daje (120.2) także przez odbicie w dolnym półdysku. Ten sam dowód na odcinku przesuniętym działa przy dowolnym punkcie ze stałym zapasem od obu końców.

## 3. Dzielenie i osłona rekurencyjna

Oznaczmy przez $M(t)$ supremum $|I_z(g)|$ dla $|z|\le t$ i $\|g\|_{\infty,D}\le1$, przez $S(t)$ to samo dla $g=1$. Dla każdego ustalonego $z$ kładziemy
$$
 h(w)=\frac{g(w)-g(w_0)}{b(z,w)-b(z,w_0)} .
$$
Mamy $\|h\|\le C\|g\|$ z zasady maksimum dla ilorazu przez $w-w_0$ na coraz większych współśrodkowych okręgach. W pochodnej poniżej trzymamy ten $h$ **ustalony** i różniczkujemy w innym parametrze $\xi$.
$$
 I_z(g)-g(w_0)f(z)
   =R^{-1}\left.\partial_\xi I_\xi(h)\right|_{\xi=z}-b(z,w_0) I_z(h).
$$
Zatem przy $t+\delta$ w mniejszym dysku
$$
 M(t)\le S(t)+C\left((R\delta)^{-1}+\sup|b(\cdot,w_0)|\right)M(t+\delta).\tag{120.3}
$$
Ta sama osłona bez $S(t)$ obowiązuje dla lewej strony (120.1) po odjęciu wyrazu głównego i podzieleniu przez normę.

Weźmy stałe duże $A$ i $\delta=A/R$. Dla dużych $R$ mnożnik przy $M$ jest $\le1/3$. Iterujemy od $0$ do $j=\lfloor aR/(4A)\rfloor$. Wyrazy skalarne sumują się do najwyżej
$$
 \sum_{l\ge0}3^{-l}\exp(\epsilon_R A l)\le 2,
$$
a ostatni kosztuje $\le3^{-j}\exp(o(R))=o(1)$. Ten sam argument od $t=A/R$ daje $\limsup M(A/R)\le 2$ dla każdego dostatecznie dużego stałego $A$. W wersji (120.3) dla różnicy z $t=0$ otrzymujemy więc granicę górną $2C/A$. Wysyłamy $A$ do nieskończoności. To dowodzi (120.1).

**Użycie.** Wystarcza, aby $b(z,w)$ zbiegało na nieco większym dysku do holomorficznej funkcji $b_0(w)$ z $b_0(w_0)=0$, $b_0'(w_0)\ne0$. Promień wybieramy wtedy mały i stały. Czynnik niezależny od $w$ o module 1 na rzeczywistej osi można usunąć przed sprawdzeniem hipotez. Dla dowolnych stałych $l$ lemat pozwala też zastępować całkowanie w $l$ zmiennych przez wartości w środkach, jeśli funkcja jest wspólnie ograniczona na iloczynie dysków. Przy rosnącym $l$ użyjemy sumowalnej osłony w [CXXVI](ALFA_CXXVI.md).
