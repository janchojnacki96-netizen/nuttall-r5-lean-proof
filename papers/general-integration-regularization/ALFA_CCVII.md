# Alfa CCVII · jedna lista kosztów dla wszystkich rzędów

17 grudnia 2026 · [A4 i A7](PLAN_ABC_PO_CXCVIII.md) · [Bloki](ALFA_CLXXVI.md) · [Oszacowania](ALFA_CCV.md)

**Wynik.** Profil z CLXXVII przy (176.1) można z dokładnością $o(1)$ obliczać z jednej listy niezależnej od $r$. Dla dwóch dopuszczalnych cięć CLXXVI różnica profili jest $o(1)$ również na samym podciągu spełniającym (176.1). Oba porównania są niezależne od analizy wyznaczników.

## 1. Kiedy (176.1) obejmuje wszystkie duże rzędy

Przy danych XXXV §1 warunek (176.1) dla każdego $J\Subset(0,1)$ na pełnym ciągu jest równoważny
$$
 \limsup_{X\to\infty}\frac{\log(1+n(X))}{\log X}\le1,\qquad
 n(X)=\#\{j:a_j\le X\}.\tag{207.1}
$$
Istotnie dla prawego końca $d<1$ wkład do (176.1) jest wtedy $O(r^{d+o(1)}\log T)$. Odwrotnie, dla $0<s<1$ bierzemy $r=\lceil (X/a_1)^{1/s}\rceil$. Wagi z $[X/2,X]$ leżą w dowolnym ustalonym otoczeniu $s$ dla dużych $X$. Ich liczba jest $o(r/T)$ przez dolną osłonę $\log2$ każdego składnika. Sumowanie po przedziałach dyadycznych daje $n(X)=O_s(1+X^{1/s})$. Wysyłamy $s$ do 1. Powtórzenia ograniczonego rzędu nie mają wpływu.

## 2. Cięcia raz na zawsze

Na osi $u=\log(a/a_1)$ bierzemy punkty $t_j=\sqrt j$ dla całkowitych $j\ge1$. W środkowej trzeciej części każdego $[t_j,t_{j+1}]$ wybieramy jedno cięcie oddalone od wszystkich węzłów o co najmniej $e^{-3t_j}$ dla dostatecznie dużego $j$. Można tak zrobić przez (207.1), bo łączna wykluczona długość to $O(e^{(-2+o(1))t_j})$. Początek dzielimy dowolnie na skończenie wiele komórek poza węzłami. Pierwszą wagę wyłączamy. W każdej niepustej komórce $I_i$ ze środkiem $u_i$ i $n_i$ węzłami z powtórzeniami mierzymy
$$
 \mathcal L_i=\max_{0\le l<n_i}
 \left|\sum_{j\in I_i}\sum_{d=0}^{d_0}p_{jd}(-1)^d
 \left.\partial_a^d(\log(a/a_1)-u_i)^l\right|_{a=a_j}\right|,
 \qquad D_i=(-\log\mathcal L_i)_+ .\tag{207.2}
$$
Pomijamy tożsamościowo zerowe składniki. Z (176.3) wynika dodatniość $\mathcal L_i$. Współrzędną zmieniamy na $x=u/T$. Dla $u_i/T\in J\Subset(0,1)$ mamy szerokość komórki $\asymp_J h$ w $x$, gdzie $h=T^{-2}$. Przejście do momentów w $x-u_i/T$ dzieli każdy moment przez $T^l$. Zmienia koszt o co najwyżej $n_i\log T=o(R)$, $R=r/T$. Na większym zwartym $J'$ nowe cięcia spełniają (176.2), bo każdy logarytm kosztuje $O_{J'}(T)$, a liczność jest $\le r^{\max J'+o(1)}$. Dotyczy to cięć w otoczeniu $J$, a dla pozostałych porównań można jeszcze powiększyć $J'$.

## 3. Porównanie dwóch podziałów

Niech oba podziały mają lokalnie szerokości między $c_Jh$ a $C_Jh$ w $x$ i (176.2) na powiększonej karcie. Mierzymy teraz wszystkie momenty w $x$ ze środkiem odpowiedniej komórki. Dla dowolnego niepustego bloku $B$ pierwszego podziału, ze środkiem w $J$, pokażemy jednostajnie
$$
 L_B\le e^{o(R)}\sum_{I:\ \exists j,\ x_j\in I\cap B} L_I .\tag{207.3}
$$
Wybieramy jednomian $(x-\xi_B)^l$ realizujący $L_B$. Dla każdego $I$ z sumy przepisujemy jego dane Hermite'a na węzłach $I\cap B$ oraz zera na pozostałych węzłach $I$. Interpolujemy tylko na liście $I$. W formule Newtona okrążamy prostokąt o pionach na końcach **całego** $B$ i poziomach $\pm h$. W liczniku moduł jednomianu jest $\le1$ przy dużym $T$. Na pionach koszt mianownika to $o(R)$ przez (176.2) pierwszego podziału. Na poziomach wystarczy (176.1). Osłony działają dla każdego prefiksu listy wraz z krotnościami. Rozwinięcie iloczynów w bazie potęg $x-\xi_I$ ma koszt $\le2^{n_I}$, suma współczynników interpolantu ma więc normę $\le e^{o(R)}$. Zastosowanie funkcjonału $I$ i sumowanie daje (207.3). Nie wymaga to żadnej odległości między cięciami różnych podziałów.

Blok spotyka $O_J(1)$ komórek drugiego podziału. Stąd dla pewnego $I$ mamy $D_I\le D_B+o(R)$, $|\xi_I-\xi_B|=O_J(h)$. To samo działa przy zamianie podziałów. Jeśli wynik bloku przekracza $B_k+\eta$ dla stałego $\eta>0$, (77.3) wymusza położenie w stałym $J\Subset(0,1)$ oraz $D_B=O_J(R)$. Zatem wynik komórki $I$ jest mniejszy co najwyżej o $o(1)$ przez ciągłość $R_k,1/v$ na większej karcie. W pozostałym przypadku sam składnik $B_k$ daje dokładność $\eta$. Wysyłamy $\eta$ do zera.

Dla dwóch podziałów CLXXVI dowodzi to niezależności od wyboru cięć pod samym (176.1) na badanym ciągu. Przy (207.1) z §2 otrzymujemy dodatkowo
$$
 M_{\rm bl}(r)=P(T)+o(1),\qquad
 P(T)=\max\left(\{B_k\}\cup
 \left\{R_k(u_i/T)-\frac{kT D_i}{2 e^T v_{u_i/T}}:\ 0<u_i<T\right\}\right).\tag{207.4}
$$
Każdy koszt z (207.2) wyznacza się tylko raz. Żaden wynik tego porównania nie korzysta z postulowanej równości $E_r=M_{\rm bl}+o(1)$.
