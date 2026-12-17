# Alfa CXXXIII · od testu interpolacyjnego do minimum dla każdego dużego rzędu

17 grudnia 2026 · [Teza](ALFA_CXXX.md) · [Funkcjonał](ALFA_CXXXI.md) · [Interpolacja](ALFA_CXXXII.md) · [Zaokrąglenie](ALFA_CXXV.md)

**Zakończenie projektu (130.3).** Ważna jest różnica między pochodną ruchomej całki a całką pochodnej przy ustalonych końcach. Trzeba także zachować kasowanie wewnątrz grupy w osłonie wariacji.

## 1. Porównanie lokalnych całek na rzeczywistej osi

Przy rzeczywistym czasie i rozmiarze pomocniczym używamy na grupie $i$ jednego prostokąta (122.1) dla środka $x_i$, z pełną grupą (79.3). Prostokąt tej grupy oznaczamy przez $\mathcal R_i$. W tej części niech $\delta=o(1)$. Na karcie
$$
 \sup_{|x-s|\le h,\ x\in\mathbb R}
  \Re\mathcal P(x,\theta)\le C h R+o(R)
$$
z (79.2) i $\Re\mathcal P(s,\theta)=o(R)$. Dobieramy najpierw dysk w $w$, następnie stałe małe $h_1,h_2$ dla dwóch kierunków, a potem $h$ tak małe, by $Ch$ było mniejsze od połowy stałego spadku na bokach w skali $R$. Stałą spadku bierzemy na nieco większej karcie, niezależnie od późniejszego zmniejszania $h$. Przedział $I$ wybieramy dostatecznie blisko zera przy ustalonym $h$, jak w CXXII §4. Można następnie zmniejszyć $\delta_1$. Warunki otwarte dla małych czasów, w tym (131.1), wynikają tu z $G_x(s,c_*,0)>0$ i (95.1). W tej drodze nie jest potrzebna dolna osłona $|g'|$ z CXXVII.

Dla każdego $j\in i$ i $|y-h_j|\le q^{-3}$ porównujemy całkę (131.2) przy $x=x_i+\log(1+y)/T$ z całką tej samej pojedynczej wagi na nieruchomym prostokącie grupy. W zmiennej $u$ przesunięcie wynosi $\log(1+y)=O(w_i+q^{-3})$, a w $w$ jest również $O(w_i+q^{-3})$. Obie wielkości są $O(q^{-\nu})$ przy pewnym $\nu>0$ przez $x_i\ge s-h>0$. Zmiana kwadratowych osłon kosztuje $O(q^{1-2\nu})=o(R)$, zmiana działania centralnego $O(q^{1-\nu}/T)=o(R)$. CXXII §3 na przesuwanych bokach daje błąd $O(e^{-c_2R})$ bez użycia kasowania. Na okręgu w $y$ obie całki są analityczne, więc do $d_0$ pochodnych w środku płacimy najwyżej $d_0! q^{3d_0}$ z ewentualnym stałym mnożnikiem. Liczba wyrazów i współczynniki w (131.3) kosztują potęgę $q$ przez XXXV. Zatem
$$
 I(\theta,a)=\sum_{|x_i-s|\le h}\int_{\mathcal R_i}d\mu_i
                    +O(e^{-c_3 R}).\tag{133.1}
$$
Na nieruchomym prostokącie różniczkowanie daje dokładnie wielomiany przez (131.3). Dla (133.1) nie rozwijamy grupy w pobliżu siodła z względnym błędem.

## 2. Wybór wysokości bez założenia o odstępach sąsiadów

Przez (130.2) mamy warunek 1 z CXXVII. Z jego §1 dostajemy (127.3) z $x_i=u_i/T$ i kosztami (78.2), bo dowód tego wzoru nie używa (127.1). Bezpośrednio z (79.2)
$$
 R^{-1}\Re\mathcal P(s,\theta)=
 \frac2k v(s,\theta)\delta(a-P(\theta))+o(1).
$$
Z (132.1) mamy dla $a=1$, przy pewnym rzeczywistym $|z|\le a_0$ i $\theta=\theta_b+z/T$,
$$
 |I(\theta,1)|\ge\exp(\Re\mathcal P(s,\theta)-o(R)).
$$
Wszystkie powyższe błędy znormalizowane przez $R$, a także ten z (131.5), mają wspólną malejącą do zera majorantę $e_q$ dla $0\le\delta\le\delta_1$. Dla (127.3) chodzi o błąd względem wyrazu głównego przed wyborem $\delta$, jak w CXXVII §1. Bierzemy $\delta=\sqrt{e_q}+T^{-1/2}$ dla dużych $q$. Wtedy $P(\theta_b+z/T)=O(T^{-2})$ i maksimum przy $a=1$ rośnie do nieskończoności. Przy $a=-1$ oraz na końcowych częściach przedziału jak w CXXIX §1 górna osłona z (131.5) daje wykładniczy zanik w skali $\delta R$. Argument ciągłości daje (129.1) dla (131.4), z $p_*\le r-c_4\eta R$.

## 3. Wariacja i wspólny mnożnik

W punkcie $(\widehat\theta,a_*)$ z (129.1) zamrażamy fizyczne prostokąty **całych grup** z §1. Dla $z=T(\theta-\widehat\theta)$ w małym stałym dysku używamy (122.4) z dodatkowym czynnikiem $N_{0,b}/N_0'$ z (36.1). Istotnie przy zachowaniu fizycznego argumentu wszystkie wielomiany, cały szereg na danym skończonym wycinku i czynnik $e^{ct^k}$ są niezmienione. Logarytm dodatkowego czynnika to $\nu_0(L_b-L')$ z $\nu_0=c/b_0+n_1$, w szczególności jego pochodna po $z$ podzielona przez $R$ zanika. Przy zaokrągleniu z CXXV zmiana tego logarytmu jest $o(1)$.

Na wszystkich prostokątach i poruszanych bokach $|q\varepsilon e^u|\le Cq$. Zatem (78.5) zachowuje koszt $-D_i+o(R)$ w osłonie logarytmu modułu **całej grupy**. Z (122.5), (129.2) po usunięciu obrotu oraz $X=o(R)$ otrzymujemy wariację $\le e^{o(R)}$ na zespolonym dysku. Dla rzeczywistego $z$ boki kosztują $O(e^{-c_5 R})$ po zsumowaniu, jak w CXXIX §2. Przez (133.1) i (129.1) skalar jest ograniczony na rzeczywistym odcinku. Dokładna zamrożona masa w środku ma moduł $M(\widehat\theta)+O(e^{-c_3 R})$. W tym kroku nie wolno sumować wariacji pojedynczych wag zamiast oszacowania (78.5).

Stosujemy CXX i CXXIX §3 w zmiennej $w$. Przy zaokrągleniu i zmianie czasu o $O(1/q)$ zachowujemy tę samą listę grup oraz obwody odniesienia. Zmiana $T$ wynosi $O(1/q)$, a wszystkie grupy przy granicach listy mają ścisły ubytek, więc nie trzeba zmieniać listy. Poza kartą przy $x_i<s-h$ działa zapas z LXXXV §1 i monotoniczności $R_k$ do $\sigma_k$, przy $x_i>s+h$ dominuje koszt na zwartych kartach. Pozostałe części obsługuje LXXIX §2. Hipoteza dla (79.4) wynika z (127.3), ponieważ po zaokrągleniu działania zmieniają się o $O(1)$ na karcie. Mamy więc wszystkie wejścia CXXV–CXXVI, łącznie z wykładniczą osłoną reszty i niezerową przekątną modelu. Błąd w module w (129.1) po (133.1) zmienia (125.5) o $o(1)$. Wynik to $\liminf E_r\ge c_*-3\eta$ dla każdego dostatecznie małego $\eta>0$. Granicę górną daje (79.1) jak w CXXVII §1. To kończy (130.3).

**Do niezależnego audytu.** Oprócz wejść z CXXVI należy sprawdzić jednostajność (131.2) dla zespolonych położeń, osłonę z pełnym kosztem (131.5), dwa różne przejścia graniczne w (132.4)–(132.5), różniczkowanie błędu na bokach w (133.1) oraz zgodność normalizacji przy obu parzystościach $m$. Przy braku (130.1) i (127.1) dowód nie rozstrzyga ogólnego przypadku. Również założenia (130.2) o wybranych grupach nie zastępuje sam wzrost liczby wag.
