# Alfa LXXIX · kontur dla całego przedziału indeksów i górna granica

17 grudnia 2026 · [Profil](ALFA_LXXVII.md) · [Grupy](ALFA_LXXVIII.md) · [Kontur lokalny](ALFA_LIII.md) · [Wybór](ALFA_LXXX.md)

**Projekt dowodu.** Dla grup z LXXVIII i funkcji $M$ z (77.5) otrzymujemy
$$
 E_r\le M(r)+o(1).
\tag{79.1}
$$
Nie zakładamy jeszcze odstępów między środkami. Korzystamy z projektów XX.2, XXIII, XXXIV–XXXVI, XXXVIII §4, XLIV, LII–LIII i LXI §1. Wyjaśniamy zmianę, której wymaga sytuacja $M(r)<\mathcal C(k)$. Wtedy stara osłona na wysokości $P=\pi/2$ może być dodatnia nawet daleko od wybranej wagi.

## 1. Dane i wielkość kontrolująca

Pracujemy na ciągach z $q=m/2\to\infty$, $s=1-p/q$, $C=kLs\to C_0>B_k$, $\theta\to\theta_0<1$, w oznaczeniach (36.1). Wtedy $S=(1-\theta)C$ spełnia oba ścisłe warunki (44.2). Dla parametru $\sigma=u_n/L$ z $X_n=((1-\sigma)^{1/k}-\theta)/(1-\theta)$ w zwartym przedziale wewnątrz $(0,1)$ piszemy
$$
 G_q(\sigma,C,\theta)=\frac{kL}{2}\Re F_*(X_n,C,\theta,1/L),\qquad
 H_n=q\Re F_{*,n}-D_n
    =\frac{2q}{kL}\left(G_q(u_n/L,C,\theta)-\frac{kL D_n}{2q}\right).
\tag{79.2}
$$
Przez (52.6) mamy $G_q=G+O(1/L)$ z dowolną ustaloną liczbą pochodnych po $\sigma,C,\theta$ na takich zwartych zbiorach. Tu $L=L(q,\theta)$, a kontrolę pochodnych daje analityczność po usunięciu czynnika $\varepsilon$ w LII §2. W górnej połowie zmienna lokalna to $u=z+u_n$. Po wyłączeniu wykładnika pierwszej wagi wkład grupy do $h$ ma postać
$$
 \frac{e^{(c/b_0)(u-u_n)}}{c_1 e^{n_1L}}\, B_n(q\varepsilon e^u)
       \exp(-q\varepsilon e^u),\qquad n_1=\deg P_1 .
\tag{79.3}
$$
Dla $t=\Re u-\Re u_{*,n}$ ograniczonego z góry stosujemy (78.5). Przy $t$ dużym dodatnim i wysokości poniżej $P$ użyjemy też bezpośrednio sumy w (78.1).

## 2. Rozszerzenie LIII na zwarty przedział

Używamy części odniesienia z XLIV §2. Wystarczają do niej (44.2) i ścisły zapas przy $X_c$ z $Y_c$. Po odjęciu macierzy odniesienia zostaje reszta od 0 do $X_c$ z interpolacją XXXVII §1. Dla $X$ blisko 0 lub 1 mamy ścisłą nierówność (44.3). Przy 0 wynika ona z $S>0$ i $l_X\alpha_X=O(1)$, przy 1 z $1+S>Pd(1-\theta_0)$. Zatem wybieramy
$$
 0<X_m<U_-<U_+<X_c<1
$$
tak, by dwa zewnętrzne wykresy z LIII §2, w tym łączniki do $y=\Im z=P-\delta_0$, były w obszarze ścisłego zapasu. W razie potrzeby przesuwamy $X_c$ bliżej 1. Wewnątrz $(U_-,U_+)$ wybieramy przedział $I_0$ obejmujący z zapasem cały zbiór, gdzie (44.3) może zawieść. Na $[U_-,U_+]\setminus I_0$ przy $y=P$ mamy zatem ścisły ubytek. Wybieramy także nieco większy $I_1$ zawierający $[U_-,U_+]$ w swoim wnętrzu, z takim samym ubytkiem na dodanych fragmentach. Stałe można ustalić na małym otoczeniu parametrów granicznych.

Na wejściu $y=P-\delta_0$ rozdzielamy sumę jak w LIII §2. Dla ustalonego $x$ stosujemy drogę w $w$ z LIII §3. Działa ona również przy $P-2\delta_0\le y\le P+H$ dla **dowolnego ustalonego** $H>0$. Rzeczywiście $\Im x\gtrsim\varepsilon$, $x=U+i\varepsilon Z_U^d y+O_H(\varepsilon^2)$, gdzie $Z_U=\theta+(1-\theta)U$, a $w(x)=2il_U+O_H(\varepsilon)$. Spadek kwadratowy na skośnym odcinku jest jednostajny przez $U$ oddzielone od 0 i 1. W (44.5) zwiększamy przesunięcie pionów po wyborze $H$, by uzyskać ubytek $c\varepsilon$ względem $\Re B(x)$ z LII §2. Tutaj $B(x)$ jest działaniem po eliminacji $w$. Długi koniec ma ten sam zanik przez dolną granicę na $\Im x$. Poziome łączniki i odwrócenie kolejności całkowania są jak w LXI §1. Nie zmieniamy wysokości ponad $P$ dla całego nieskończonego szeregu.

Przy $y=P$ oznaczmy część (53.2) bez ostatniego wykładnika przez
$$
 J(U)=2(l_U\alpha_U-Sv_U)-2l_U Z_U^d P .
$$
Na całym przedziale jest ograniczona z góry. Bierzemy $H$ tak duże, by $J(U)-2l_U Z_U^d H<-3$. W LIII §4 zachowujemy odcinek $|t|\le t_0$ o nachyleniu $-\kappa$, z $\delta_0=\kappa t_0$ małym. Po prawej zostajemy na $\Im u_{*,n}-\delta_0$. Po lewej na $-T\le t\le-t_0$ zostajemy na $\Im u_{*,n}+\delta_0$, po czym w $t=-T$ idziemy pionowo do $P+H$ i dalej na tej wysokości. Tu $T$ wybieramy duże, stałe, po $H,\delta_0$. Wszystkie kawałki ograniczamy do środkowego przedziału i dołączamy piony do wysokości wejściowej na końcach.

- Dla $t_0\le |t|\le T$ obie różnice z (53.2) mają ujemny zapas **względem siodła tej samej grupy**, bo $U=X_n+O_T(\varepsilon)$. Na pionie przy $-T$ zmiana w $y$ ma pochodną $\le-2l_U Z_U^d+e^{\Re u}+O_H(\varepsilon)<-c$ po podzieleniu przez $\varepsilon$. Wystarczy też porównanie wartości przez rozwinięcie (53.2).
- Dla $t<-T$ mamy już bezwzględny ubytek przez wybór $H$. Dla $t>T$ ubytek daje $-e^{\Re u}\sin(\delta_0/2)$ po zwiększeniu $T$. Tu każdy składnik liczymy osobno, gdyż $h_j\ge0$ w (78.1). Na pionach końcowych z $y>P$ koszt od $e^{\Re u}$ jest mały dla $t\le-T$. Dla pozostałych pionów z $y>P$ jest $O(\delta_0)$, bo w tym przypadku $t$ jest ograniczone z góry. Przy $y\le P$ wystarcza ścisły zapas na krańcach i małe $\delta_0$.
- Dla mniejszych $u_n$ poza $I_1$ mamy w całym środku $\Re u\le-cL$. Od razu stosujemy $P+H$ dla tych skończenie wielu grup, z osłonami wielomianowymi pierwotnych składników. Dla większych $u_n$ poza $I_1$ zostajemy na $P-\delta_0$, gdzie $\Re u\ge cL$. Sumowanie z połową zaniku jest identyczne z LIII §4 przez (35.3). Pierwsza waga należy do pierwszego z tych przypadków.

To rozdziela bezwzględny ubytek od straty liczonej względem lokalnego siodła. W tym drugim przypadku używamy (78.5) i (79.3), zatem koszt w wykładniku to najwyżej $H_n-cq\varepsilon+o(q/L)$. Na centralnym odcinku odrzucamy wyraz z $-c q\varepsilon$ i zachowujemy oba spadki kwadratowe z LIII. Argumenty $w$ leżą w odległości co najmniej $(\log q)^{-8}$ od $K$. Jeśli $\max_{X_n\in I_0} H_n\le o(q/L)$, dostajemy rozkład miary z (53.1) na błąd $O(e^{-c q/L})$ w wariacji oraz centralne pary z osłoną
$$
 \|\mu_n\|_{\rm TV}\le \exp\big(H_n+o(q/L)\big).
\tag{79.4}
$$
Maksimum po zbiorze pustym wynosi $-\infty$. Na wybranych kartach z (78.6) koszt $o(q/L)$ w (79.4) można zastąpić przez $O(J\log q)$, przez (78.4) dla $l\le J$ i ogon (78.6). Stałe w osłonach są jednostajne na wskazanych zwartych zakresach. Liczba grup w $I_1$ jest wielomianowa w $q$.

## 3. Znak z zapasem

Dla $q\sim r$ rozważmy rozmiary z $C\ge M(r)+\eta$ dla stałego $\eta>0$. Na ciągach z ograniczonym $C$ i $\theta_0<1$ dla $X_n\in I_0$ mamy jednostajnie $H_n\le-c q/L$. Aby to sprawdzić, wystarczy przejść do podciągu o zbieżnym $u_n/L$ w zwartym zakresie. Dla $kLD_n/(2q)\to\infty$ wniosek jest natychmiastowy. W przeciwnym razie bierzemy dalszą granicę $b$ i zastępujemy $u_n/L$ przez $u_n/\log r$, $kLD_n/(2q)$ przez $b_{n,r}$ z błędem $o(1)$. Z (77.2) w granicy $G(\sigma,C_0,\theta_0)-b\le G(\sigma,C_0,0)-b\le-v_\sigma\eta$. Dlatego cała wariacja jest wykładniczo mała. Z (23.3) i rozwinięcia XX.2 iloraz wyznaczników dąży do 1.

Bierzemy $m=\lceil 2r+2r(M(r)+2\eta)/(k\log r)\rceil$. Dla $p\le r$ w pasie i $\theta\to\theta_0<1$ warunek na $C$ jest spełniony. Pozostałe granice, w tym $\theta\to1$, małe rozmiary i daleki ogon, wyklucza dokładnie redukcja XLIV §1. Przez ciągłość od dodatniego ogona i XXI §1 mamy $SR_r$. Zmniejszając $\eta$ otrzymujemy (79.1).

**Wersja do użycia w zerze.** Przy $q\sim r$ również bez wymogu $p\le r$ wniosek $T_{p,m}(0)>0$ zachodzi, jeśli $kL(q,0)(1-p/q)\ge M(r)+2\eta$ i wyrażenie z lewej jest ograniczone. Istotnie $L(q,\theta)\ge L(q,0)$, a argument wykluczający zera dla tego rozmiaru korzysta tylko z $p/q$, nie z $p\le r$. W [LXXXI](ALFA_LXXXI.md) wykorzystujemy tę obserwację przy znikającym profilu.

**Do audytu.** Niezależnie skontrolować odcinek na wysokości $P+H$, połączenia przy $U_\pm$, wejścia XX.2 i XXIII oraz osłony odniesienia XLIV. Nie wolno używać samego (79.4) do uzasadnienia znaku przy $H_n$ bliskim zeru.
