# Alfa CLVII · tempo z profilem po odcięciu

17 grudnia 2026 · B i C · [Pion](ALFA_CLVI.md) · [Porównanie](ALFA_CXIX.md) · [Dokładne minimum](ALFA_CXLVII.md)

**Projekt twierdzenia.** Przyjmijmy obie klasy z CXIX, każdą z osobna, z ich wejściami analitycznymi. W CLII wybieramy stałe $K,d,\delta_0$ jak tam. Wymagamy (152.1) wyłącznie dla grup z $dT<u_i\le(1+\delta_0)T$, które **nie** spełniają (156.1) z ustaloną $0<\lambda<c_{\rm v}$. Przez $M_d$ rozumiemy (77.5) na $u_i\le dT$. Wtedy
$$
 E_r=\max(M_d(r),J(r))+O(W/T).\tag{157.1}
$$
Jeśli $M_d\le(1-\epsilon)/W$ dla stałego $\epsilon>0$, działają (38.7) i (142.1). Dla grup z (156.1) nie wolno w ogólności zastępować $M_d$ przez pełne $M$ z błędem $O(W/T)$, zob. [CLVIII](ALFA_CLVIII.md).

**Dowód.** Ustalamy podział przed zmianą $p,q,\theta$. Dla ogona spełniającego (156.1) wybieramy $a$ z $c(a)>\lambda$ i stosujemy CLVI. Dla pozostałych usuwanych grup działa CLII §§1–2. Suma obu perturbacji jest mniejsza od dowolnej ujemnej potęgi $q$ w wariacji. W szeregu Fredholma używamy tej samej macierzy odniesienia z pierwszej wagi. Różne drogi dla dodatkowych wpisów są dopuszczalne przez liniowość całek momentów. Przy wstawieniu co najmniej jednego punktu z tych dróg zyskujemy wykładniczy czynnik jak w CI, CXIX. Zagrożenie od dużych lokalnych mas przy dolnym oszacowaniu ogranicza się tam przez wybór okien z (93.4).

**Skok.** Dla grup z (156.1) mamy $A_i\ge a_1 r^{1-O(s_J^{2k})}$. W stałym małym dysku zmiennej potęgi przy zerze $\Re Y\ge1/2$. Z XXXV po zsumowaniu pierwotnych składników zyskujemy $\exp(-r^{1-o(1)})$ na tym dysku. Trzeba porównać ten zanik z maksimum fazy na promieniu, bo sama osłona $\exp(O(q))$ nie wystarcza. Przy $\theta=0$ z (38.2) po wyłączeniu $2s\log s$ reszta jest analityczna. Zatem pochodna maksimum po $s$ wynosi $-2\log(1/s)+O(1)<0$, a po $\varepsilon$ jest ograniczona przy stałym $s$. Przy $q\ge q_J$ mamy $e(q)\le e(q_J)$ i pochodna po $\varepsilon$ jest dodatnia przez ten sam wzór. Przy $q<q_J$ dopuszczalny spadek $q$ daje zmianę $e$ rzędu $O((r^{-1}+r^{-\delta}/T)/T^2)$. Z $d_0(r,q_J)=O(T/r)$ i ograniczenia na $s$ w CLVI dostajemy
$$
 q d_0(p,q)\le O(T+r^{1-\delta}W/T).
$$
Przy dopuszczalnym dodatnim czasie skoku z (38.3) zachowujemy tę osłonę dla $q(D_\theta-u\rho)$ na dużej półosi, a na zwartym początku działa ujemny zapas. Długość do $2u_*$ i całkowanie dalej jak w XXXVIII §1 kosztują co najwyżej wielomian w $r$. Ponieważ $\delta>0$ jest stałe, przywrócenie pełnego skoku do $z-\rho\le q^{-1/2}$ kosztuje nadal $\exp(-r^{1-o(1)})$ dla tych grup. Na dalszym odcinku stosujemy do zatrzymanej sumy CXVIII §2, gdzie $a_j\le C r^d$.

**Poziomy.** Budujemy $P_r,q_S$ tylko z zatrzymanych grup jak w CXIX §1. Porównanie daje $P_r=M_d+O(W/T)$. Poziomy potrzebne od $q_0=\max(q_S,q_J)$ w CXIX §2 i CXLVII spełniają dolną granicę CLVI po ewentualnym zmniejszeniu stałego $\delta$. Dla $\theta\to1$ używamy pełnej funkcji jak w CXVIII §3. W ten sposób dowód (119.1) daje (157.1), a CXLVII stosuje się z $M_d$ w (147.1). Nigdzie nie wymagamy, by usunięte grupy miały małe wartości skalarnego profilu.

**Dawne pytanie o $b>k/2$.** W przykładzie CLII dla każdego ustalonego $b>0$, $r_i=\lfloor b u_i e^{u_i}\rfloor$, mamy $Z_i=O((W/T)^{1/k})=o(s_J^2)$. Grupa $i$ spełnia (156.1), późniejsze także. Poprzednie mają $M_d=O(T^{-1/2})$ lub zero. Otrzymujemy (142.1) oraz $E_{r_i}\sim1/W$ dla każdego takiego $b$. Ponieważ $v_{u_i/T}\sim W/(2k)$, pełny profil tej konkretnej rodziny jest poniżej $J$ od pewnego miejsca. Tu zachowujemy również (119.1).
