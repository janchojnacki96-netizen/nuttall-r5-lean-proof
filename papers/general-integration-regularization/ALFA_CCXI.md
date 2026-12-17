# Alfa CCXI · cena grupy i wybór czasu przy remisie ze skokiem

17 grudnia 2026 · [B2–B4](PLAN_ABC_PO_CXCVIII.md) · [Dane](ALFA_CXC.md) · [Odzyskanie](ALFA_CXCI.md) · [Złożenie](ALFA_CCXII.md)

Rozważamy $k_c\le k<1/2$, $f=e^{-Y}+\sum_j d_j e^{-a_jY}>0$, $Y=e^{t^k}$, $1<a_j\uparrow\infty$, $|d_j|\le C a_j^C$ i (91.5). Zachowujemy stały podział (99.1) oraz koszt $D_i$ z (78.2) po połączeniu grupy. **Usuwamy ostatnią nierówność (190.1)**. Liczymy $M_d$ na grupach z początkiem $u_i=\log A_i\le dT$, z $d$ jak w CLXXI. Rozpatrujemy ciągi $M_d\to0$, $T=\log r$, $W=\log T$, $J=kT(q_J/r-1)$, $b=1-r/q_J\sim1/(kTW)$ z pełnej funkcji. Dla usuniętych grup
$$
 Z_i=(1-u_i/T)_+^{1/k},\quad c^2=\max Z_i,\qquad
 \lambda_r=c^2/b^2.
$$
Zakładamy $c\to0$. Przy dowolnych kosztach **nie wyprowadzamy** tego z samego $M\to0$.

## 1. Ograniczona skala

Niech $\lambda_r\le K$ i $L_r=rb$. Używamy $\ell_i=Z_i/b^2$, $\delta_i=D_i/L_r$. Przy $\Psi$ z CLXIII oraz $\Psi(x)=-\infty$ dla $x\le0$ kładziemy
$$
 S_r=\max\left(\{0\}\cup\{\Psi(\ell_i)-\delta_i/2\}_i\right).\tag{211.1}
$$
Na poziomach $q=r+r(J+h/W^2)/(kT)$ i w czasach $\theta=z b^2$ graniczna wysokość po podzieleniu przez $L_r$ dla pary granicznej $(\ell,\delta)$ to
$$
 G_{\ell,\delta}(z)-2h,\qquad
 G_{\ell,\delta}(z)=2\Psi(\ell-z)-\delta .
$$
Dla skoku z CLXV §3 analogiczna wysokość to $G_0(z)-2h$, gdzie
$$
 G_0(z)=\max_{v>0}\{2-2\log v-2/v-zv\},\quad
 G_0(0)=0,\quad G_0'(z)=-v_z,\quad v_z=2/(1+\sqrt{1+2z}).
$$
Równanie na maksimum wynika z różniczkowania, a $G_0$ jest ściśle wypukła. Funkcje $G_{\ell,\delta}$ są ściśle malejące i ściśle wklęsłe na swojej skończonej części. Rzeczywiście $2\Psi'=a(x)$ dla $x<1/2$, a $2\Psi'=1/x$ dla $x>1/2$. Obie pochodne maleją i zgadzają się w punkcie łączenia.

**Jedna grupa.** Dla $\ell_i\to\ell>0$, $\delta_i\to\delta<\infty$ jej próg to $h_g=\Psi(\ell)-\delta/2$. Przy $h<h_g$ rozwiązanie $z=\ell-\Psi^{-1}(h+\delta/2)$ jest dodatnie. Przy $h>h_g$ wypada na lewo od dopuszczalnego przedziału. Jeśli $h_g<0$, wygrywa skok. Jeśli $h_g>0$, wygrywa grupa. Przy $h_g=0$ porównujemy funkcje w małym **dodatnim** czasie.

- Dla $\ell<1$ mamy $G_{\ell,\delta}'(0)<-1$. Przy $\ell=1$ pochodne są równe, ale $G_{1,\delta}(z)=\log(1-z)<-z<G_0(z)$ dla małego $z>0$. W obu przypadkach wygrywa skok.
- Dla $\ell>1$ mamy $G_{\ell,\delta}'(0)>-1$. Wygrywa grupa na poziomie z $h<0$, na którym skok jest już mały przy jej przejściu przez zero. Osłona skoku tylko w czasie zero nie wystarcza.

Dla $\delta_i\to\infty$ grupa jest pomijalna w tej skali. Dla $\delta_i\to0$ odzyskujemy koszt zerowy. Przy $\ell=0$ dowolny koszt jest dopuszczalny.

## 2. Wiele par

Zbiór par $(\ell_i,\delta_i)$ domykamy w $[0,K]\times[0,\infty]$ i dodajemy punkt $(0,\infty)$. Na dowolnym ciągu wybieramy podciąg z granicą zbiorów w metryce Hausdorffa, używając współrzędnej $\delta/(1+\delta)$. Oznaczamy granicę przez $P$. Dla małych $z\ge0$ bierzemy
$$
 G(z)=\max\left(G_0(z),\ \sup_{(\ell,\delta)\in P}G_{\ell,\delta}(z)\right).
$$
Wkład równy $-\infty$ pomijamy. Do maksimum w małym otoczeniu zera wystarczy $\ell-z\ge\epsilon$, $\delta\le C$ przez zachowanie $\Psi$ i obecność $G_0$. Po obcięciu wysokości od dołu poniżej minimum $G_0$ dostajemy funkcję ciągłą na zwartym zbiorze. Zatem obwiednie zbiegają jednostajnie, $2S_r\to G(0)$.

Nazwijmy czas regularnym, jeśli wygrywa sam skok ze ścisłym zapasem albo jedna para $(\ell,\delta)$, ze ścisłym zapasem nad skokiem i $\ell-z\ne1/2$. Przy jednej parze wymagamy zapasu nad pozostałymi tylko **poza każdym ustalonym otoczeniem** tej pary. Wystarczą czasy regularne dowolnie bliskie zera od prawej.

**Lemat wyboru.** Taki wybór jest zawsze możliwy, jeśli zbiór pozycji $\ell>0$ z co najmniej jedną skończoną ceną w $P$ jest przeliczalny. Obejmuje to dowolną stałą liczbę grup z dodatnimi położeniami granicznymi, także przy dowolnych remisach. Dla każdej pozycji zachowujemy tylko najniższą cenę. Dla dwóch różnych pozycji różnica skończonych wysokości jest ściśle monotoniczna przez ścisły spadek $\Psi'$. Para przecina skok najwyżej dwa razy przez ścisłą wklęsłość różnicy. Wyłączamy te zbiory i punkty $z=\ell-1/2$. Usunęliśmy najwyżej przeliczalnie wiele czasów. Ścisłe oddzielenie poza otoczeniem wynika ze zwartości.

W wybranym $z_0$ kładziemy $h_0=G(z_0)/2$. Zachodzi $h_0<G(0)/2$ i $h_0\to G(0)/2$ przy $z_0\downarrow0$. W przypadku zwycięskiej pary wszystkie bliskie pary mieszczą się w jednej z dwóch niezdegenerowanych kart (190.2). Przy $\ell=1/2$ i jednej grupie korzystamy z gałęzi rzeczywistej w dodatnim czasie. Przy konkurencji ze skokiem wolno mieć $h_0<0$.

## 3. Rosnąca skala bez ograniczenia liczby pozycji granicznych

Dla $c/b\to\infty$, $c\to0$ kładziemy
$$
 U=\log(\sqrt2/c),\quad L_r=r/(kTU),\quad
 \ell_i=Z_i/c^2,\quad \delta_i=D_i/L_r,\qquad
 A_r=\min_{\ell_i>0}(\delta_i-\log\ell_i).\tag{211.2}
$$
Tu $A_r$ jest liczbą, a $A_i$ w definicji grupy oznacza jej pierwszą wagę. Zakładamy na razie $A_r=O(1)$. Na poziomie $q=r+r/(kT(U+h))$ i w czasie $\theta=z c^2$ graniczna wysokość w jednostkach $L_r$ wynosi $\log(\ell-z)-\delta+2h$, dla $\ell>z$. W zerze wygrywa najniższe $\delta-\log\ell$. Próg to $h=A_r/2$ z błędem zanikającym przy przejściu do granicy. Dodatni czas pojawia się po stronie **większego** $h$.

Bierzemy podciąg jak w §2 oraz $G(z)=\sup_P(\log(\ell-z)-\delta)$, z pominięciem $\ell\le z$. Przez ograniczenie $A_r$ dla małych $z$ wystarczy $\ell-z\ge\epsilon$, $\delta\le C$. Funkcja jest lokalnie lipschitzowska i różniczkowalna prawie wszędzie. Można to też uzyskać przez dodanie $C' z^2$, po którym wszystkie istotne funkcje są wypukłe na wspólnym krótkim odcinku. W punkcie różniczkowalności każda maksymalizująca para ma tę samą pochodną $-1/(\ell-z)$, zatem to samo $\ell$ i tę samą cenę. Mamy jednoznacznego zwycięzcę nawet dla nieprzeliczalnej granicy zbiorów par. Przy $h_0=-G(z_0)/2$ mamy $h_0> -G(0)/2$ z różnicą dowolnie małą. Nie ma połączenia dwóch gałęzi przy $\ell-z=1/2$ w tej skali.

## 4. Dlaczego warunek w §2 jest istotny dla metody

Dla zbioru par $\ell\in[1/2,1/2+\eta]$, $\delta=2\ell-1$ mamy przy $0<z<\eta$ jedynego zwycięzcę $\ell=z+1/2$, bo $2\Psi'(1/2)=2$. Dla dostatecznie małych $z$ pokonuje skok przez $2\Psi(1/2)>0$. Każdy taki czas trafia dokładnie w połączenie gałęzi. To przeszkoda dla doboru niezdegenerowanego siodła w modelu granicznym, bez wniosku o fałszywości wzoru. Sama różniczkowalność obwiedni nie wystarcza w §2.
