# Alfa CCII · obliczalny przedział dla minimum bez testu równości

17 grudnia 2026 · [C7](PLAN_ABC_PO_CXCVIII.md) · [Istnienie](ALFA_CCI.md) · [Certyfikaty](ALFA_CCIII.md)

**Twierdzenie.** Przy wymiernych danych skończonej listy z CLXXX, $0<k\le1$, obiecanej dodatniości i ustalonym $r\ge2$ można obliczyć całkowite $L,U$ takie, że
$$
 L\le m_f(r)\le U,\qquad U-L\le 2r-2.\tag{202.1}
$$
Jeśli $L\ge r-1$, wystarczy szerokość $r-1$. Przy $k=1$ szerokość $r-1$ wystarcza zawsze. Dla $r=1$ minimum to 0. Nie zakładamy, że $m_f(r)$ samo jest ograniczone przez $2r-2$.

## 1. Ścisłość po przesunięciu

Załóżmy $h=g_s$ z $SR_r(h)$ i $s\ge r-1$ albo $k=1$. Wówczas $h$ ma ciągłe pochodne do rzędu $r-1$ w zerze, a przy $k=1$ wszystkich rzędów. Dla $2\le p\le r$ badamy $T_{p,s+p-1}$ na $t\ge0$. W wierszu $i=0,\dots,p-1$ po wyjęciu znaku $(-1)^i$ mamy wektor
$$
 I^{p-1-i}V(t),\qquad V(t)=(h(t),h'(t),\ldots,h^{(p-1)}(t)).
$$
Całki działają współrzędnie. Tożsamość wynika z różniczkowania całek przesunięć i zaniku pochodnych w nieskończoności. Znak wierszy znosi podpis wyznacznika. Odwrócenie wierszy wnosi $\epsilon_p$. Pierwszy wiersz to teraz $V(t)$, pozostałe są całkami z wagami $1,w,\ldots,w^{p-2}/(p-2)!$. Przez wieloliniowość i uporządkowanie zmiennych dostajemy
$$
 T_{p,s+p-1}(t)=
 \int_{0<w_1<\cdots<w_{p-1}}
 \frac{\prod_{i<j}(w_j-w_i)}{\prod_{i=0}^{p-2}i!}
 \epsilon_p\det[V(t+w_i)]_{i=0}^{p-1}\,dw_1\cdots dw_{p-1},\quad w_0=0.\tag{202.2}
$$
Iloczyn w liczniku dotyczy tylko $1\le i<j\le p-1$. Zbieżność bezwzględna wynika z zaniku na ogonie. Zlewanie węzłów kolumnowych w definicji $SR_r(h)$ daje nieujemność podpisanego wyznacznika, również przy $t=0$.

Dla każdego $t$ wektory $V(t+w)$ z $w>0$ rozpinają całą przestrzeń, bo w przeciwnym razie zależność liniowa dawałaby zerowy wrońskian na ogonie wbrew CLXXX. Ponieważ $V(t)\ne0$, można uzupełnić go do bazy takimi wektorami. Po uporządkowaniu i przez ciągłość całka jest ściśle dodatnia. Dla $p=1$ wystarcza dodatniość $h$. Indukcyjnie po $p$ i potem po poziomach, korzystając z (196.2) oraz ścisłości niższych rozmiarów, ścisły znak rozmiaru $p$ utrzymuje się od $s+p-1$ wzwyż, także w zerze. Zatem wszystkie testy są ścisłe przy $s+r-1$.

## 2. Dwa skończenie sprawdzalne świadectwa

**Góra.** Dla $m\ge2r-2$ lub przy $k=1$ można potwierdzić ścisłe znaki wszystkich wyznaczników na $[0,\infty)$, jeśli rzeczywiście są ścisłe. Używamy CLXXX dla ogona. Na domkniętym odcinku wpisy są ciągłe z efektywnymi osłonami. Dla $l\le m$ korzystamy z $g_m^{(l)}=(-1)^l g_{m-l}$. Dla $l>m$ przy $k=1$ wystarczają pochodne elementarne. Przy $j>0$ przybliżamy $g_j(t)$ całką $w^{j-1}f(t+w)/(j-1)!$. Na każdym ograniczonym prostokącie przedziały wymierne z osłonami potęg i wykładniczej zbiegają przy zagęszczaniu podziału, również w zerze.

Dla jawnego ogona tej ostatniej całki wybieramy całkowite $d$ z $kd>1$. Z $e^{b_0 x^k}\ge b_0^d x^{kd}/d!$ wyszukujemy $X\ge1$ z $a_1 b_0^d X^{kd-1}/d!>2+\max_j|\nu_j|b_0$. Wtedy $|f(x)|\le\sum_j|C_j|e^{-2x}$ dla $x\ge X$ w oznaczeniach CLXXX. Pozostały ogon całkujemy przez części. Wyznaczniki liczymy przedziałowo na kolejnych podziałach, zwiększając też precyzję. Dodatnie minimum na zwartym odcinku gwarantuje zakończenie przy ścisłym znaku. Przy styku procedura może trwać bez końca.

**Dół.** Przy niepowodzeniu na poziomie $m$ szukamy ujemnego podpisanego minoru wartości na wymiernych węzłach jak w CXCIX. Przeliczamy wszystkie dotychczasowe próby z rosnącą precyzją. To zakończy się przy porażce, również jeśli w (67.1) naruszona była wyłącznie ścisłość niższego rozmiaru. Znaleziony świadek podnosi dolną granicę do $m+1$ przez dziedziczenie.

## 3. Zakończenie

Startujemy z $L=0$, bez górnej granicy. Na etapie $n$ wykonujemy kolejną porcję obu poszukiwań dla poziomów $0,\ldots,n$, w górnym teście wyłącznie na dozwolonych poziomach. Zachowujemy największe $L$ i najmniejsze uzyskane $U$. Zatrzymujemy się, gdy
$$
 U\le \max(L,r-1)+r-1
$$
lub przy $k=1$ gdy $U\le L+r-1$. W pierwszym warunku dla $k=1$ używamy wyłącznie drugiej, mocniejszej reguły.

Istotnie $M=m_f(r)$ jest skończone przez CCI. Gdy $M>0$, świadek dla $M-1$ ostatecznie da $L=M$, a dla $M=0$ już tak jest. Z §1 przy $s=\max(M,r-1)$ uzyskamy ścisły sukces na poziomie $\max(M,r-1)+r-1$. Dla $k=1$ stosujemy $s=M$. Zatem algorytm zakończy się, być może wcześniej. To dowodzi (202.1). Jeśli dolna i górna granica się spotkają, otrzymujemy dokładny certyfikat. W innych przypadkach trzeba rozstrzygnąć pozostawione poziomy. Nie jest potrzebny próg rzędu z CLXII.

**Uwaga o ścisłości.** Warunek $s\ge r-1$ zapewnia poprawność zlewania węzłów przy zerze. Nie zakładamy istnienia pochodnych $f$ w zerze przy ułamkowym $k$. Przy wyłącznie obliczalnych rzeczywistych danych bez informacji o dominującym wyrazie nie przenosimy automatycznie procedury wyboru odcięcia.
