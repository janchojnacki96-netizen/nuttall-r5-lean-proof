# Alfa XCVIII · zespolona suma Gaussa i znak w przykładzie granicznym

17 grudnia 2026 · [Punkty 2 i 8](STATUS.md#kolejnosc) · [Rezonans](ALFA_XCVII.md) · [Test](check_alfa_xcvii_xcviii.py)

**Cel.** Dokończyć projekt (97.2) z użyciem tego samego ilorazu wyznaczników co w XCVI. Tu liczba istotnych indeksów rośnie prawie jak $\sqrt q$. Ich suma po uwzględnieniu faz jest mniejsza od sumy modułów o czynnik rzędu $\sqrt{\log q}$.

## 1. Suma wokół rzeczywistego indeksu

Trzymamy $\theta_*,C,n_*$ z (97.3), (97.6) i na razie rzeczywisty parametr $p=q(1-C/(kL))$. Niech $A(n)$ oznacza gładki mnożnik górnej masy z (61.4) bez $d_n,e^{-n},e^{qF_*}$, z czynnikiem $q^{-1/2}$ i bez jądra. Ponieważ w (97.1) wielomiany to stałe i $c/b_0=0$ w notacji (79.3), mamy $|A(n)|\asymp q^{-1/2}$, a pochodne logarytmiczne po $x$ są ograniczone na karcie. Rozważmy okno $|n-n_*|\le T^2\sqrt{n_*}$. Z (97.4) można na zewnątrz pominąć wszystkie składniki z błędem mniejszym od każdej potęgi $q^{-1}$, również po późniejszym koszcie $e^{O(T)}$ w module.

Dla $s_n=n-n_*$ w oknie piszemy
$$
 \Lambda=-n_*\big(H''(n_*)+i\psi''(n_*)\big).
$$
Z (97.3)–(97.5)
$$
 \Re\Lambda=1+O(1/T),\qquad \Im\Lambda=\psi'(n_*)+O(1),\qquad
 |\Lambda|\asymp T .
\tag{98.1}
$$
Istotnie $n_*\psi''(n_*)=q(P_{0,xx}/(\Gamma T)-P_{0,x})/(\Gamma T n_*)$. Trzecie pochodne $H$ i $\psi$ mają osłony odpowiednio $O(n_*^{-2})$ i $O(T n_*^{-2})$. Stąd
$$
 H(n)+i\psi(n)=i\psi(n_*)+i\psi'(n_*)s_n-\Lambda s_n^2/(2n_*)
                   +O(T^7/\sqrt{n_*}).
$$
Zastąpienie $A(n)$ przez $A(n_*)$ ma błąd względny $O(T^2/\sqrt{n_*})$. Przy sumowaniu tych błędów wolno użyć sumy modułów rzędu $O(\sqrt{n_*})$ po wyłączeniu wspólnego czynnika.

Dla $g(u)=\exp(-\Lambda (u-n_*)^2/(2n_*))$ i każdej klasy reszt $a$ mamy
$$
 \left|\sum_{n\equiv a\bmod m_0} g(n)-\frac1{m_0}\int_{\mathbb R}g(u)\,du\right|
 \le\int_{\mathbb R}|g'(u)|du=\frac{2|\Lambda|}{\Re\Lambda}.
$$
Całkujemy różnicę od lewego końca każdego przedziału długości $m_0$. Wydłużenie sumy modelowej na wszystkie liczby całkowite kosztuje co najwyżej $O(\sqrt{n_*} e^{-c T^4})$. Całka wynosi $\sqrt{2\pi n_*/\Lambda}$ z gałęzią dodatnią dla dodatniej osi przez analityczność w prawej półpłaszczyźnie. Z (97.6) suma modeli górnych ma zatem postać
$$
 \mathfrak m=A(n_*)e^{i(\psi(n_*)-\psi'(n_*)n_*)}
    D_j\sqrt{2\pi n_*/\Lambda}\,(1+o(1)).
\tag{98.2}
$$
Błąd po wyłączeniu $A(n_*)$ jest $O_{m_0}(T+T^7)$, więc rzeczywiście $o(\sqrt{n_*/T})$. Otrzymujemy $|\mathfrak m|\asymp T^{-3/2}$ oraz sumę modułów $O(T^{-1})$. To rozstrzyga kontrolę kasowania dla tej rodziny, również przy zerowej średniej $d_n$.

## 2. Przejście do wrońskianu

Bierzemy całkowite $p=\lfloor q(1-C/(kL))\rfloor\le r$ i dopuszczamy $|\theta-\theta_*|\le A_0 T^2/q$. Jak w (96.3) za wspólny mnożnik $R$ bierzemy stosunek modelowych mas bez $d_n$ w **rzeczywistym** $n_*$. Parametr ten pozostaje stały w czasie strojenia. Dla całego okna
$$
 |x(n)-x_*|=O(T/\sqrt{n_*})=O(T^2/\sqrt q).
$$
Względny błąd pojedynczego mnożnika przy wyłączeniu $R$ jest $O_{\log}(q^{-1/2})$ przez ograniczone pochodne mieszane jak w XCVI. W pełnym oknie czasu moduł $R$ jest między ustalonymi potęgami $q$ przez (81.2) i zmianę $C$ po zaokrągleniu. Nie trzeba zachować (97.6) po zaokrągleniu. Wykorzystaliśmy tę równość w (98.2), a następnie kontrolujemy zmianę całej sumy przez sumę modułów. Błąd względny w sumie po Gaussie z LIII oraz po zaokrągleniu to $O_{\log}(q^{-1/2})$ po uwzględnieniu dodatkowego czynnika $O(\sqrt T)$.

Teraz $Z=K_*(w_{*,n_*},w_{*,n_*})R\mathfrak m$. Początkowy logarytm modułu jest $O(T)$, a obie pochodne są jak w XCVI §2. W dwóch czasach osiągamy $Z=\pm1+o(1)$ z wariacją $O(\sqrt T)$ i średnicą obu skupień $O_{\log}(q^{-1/2})$ w zmiennej $w$. Poza nimi pozostaje błąd mniejszy od każdej potęgi $q^{-1}$. Zatem działa lemat XVIII §3 i dokładnie rachunek z XCVI §3. W jednym z czasów $T_{p,2q}<0$. Zmniejszając $\eta$ otrzymujemy (97.2).

**Przykład.** Dla $k=1/4,\Gamma=3$ mamy $s=1/3<\sigma_k$ i w tej klasie projekt daje $0.26370551<\lim E_r<0.26370552$. Przedział dla $R_{1/4}(1/3)$ sprawdza [weryfikator LXXXII](verify_alfa_lxxxii.py). Działa zarówno $d_n=1$, jak i $d_n=(-1)^n$ oraz każdy dopuszczalny ciąg okresowy. W (97.1) występują wagi $n^{1/3}$, więc $\tau/\Gamma=1$ w (85.1).

**Ograniczenia.** Wynik zależy od LIII, LXXIX i osłony jądra XXIII. Wybór (97.6) korzysta z dokładnego prawa $u_n=\log n/\Gamma$, kosztu $n$ po wydzieleniu $d_n$ i ustalonego okresu. Sam warunek $\tau/\Gamma=1$ nie zapewnia żadnej z tych trzech własności.
