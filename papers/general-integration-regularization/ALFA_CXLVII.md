# Alfa CXLVII · dokładne minimum na podciągach z dominującym skokiem

17 grudnia 2026 · B i C · [Koszt](ALFA_CXLIII.md) · [Test w zerze](ALFA_CXLII.md) · [Progi](ALFA_CXIX.md)

**Projekt wniosku.** W założeniach CXLIII, na dowolnym ciągu z
$$
 M(r)\le(1-\epsilon)/\log\log r\qquad (0<\epsilon<1\text{ ustalone})
 \tag{147.1}
$$
obowiązuje (38.7) i dokładna reguła (142.1) dla wszystkich dostatecznie dużych rzędów tego ciągu. Korzystamy z dokładnego $X_f$ i parzystości z XXXVIII, a nie z zaokrąglenia wzoru (143.2). Przykładem są $r_j$ z CXLIII §3.

**Dowód.** Piszemy $W=\log T$, $T=\log r$, $q_J=X_f(r)/2$. Używamy stałej listy zatrzymanej z CXIX, po obcięciu z CXLIII. Na jej prostokącie mamy z CXIX §1 i (105.1)
$$
 C_r(q_J)=\frac{L(q_J,0)}{T}\frac r{q_J}J(r)
          =\frac{1+o(1)}W,\qquad
 P_r(q_J)=M(r)+O(W/T).
$$
Stąd $C_r(q_J)-P_r(q_J)\ge\epsilon/(2W)$. W szczególności $q_0=q_J$ przez monotoniczność różnicy z CXIX §1. Z (38.5) $X_f(p_*)=2q_J+O(1)$. Na każdym $|m-2q_J|\le A$ ze stałym $A$ i $q=m/2$ zmiana różnicy progów kosztuje $O_A(T/r)$ przez (105.3) w wersji CXIX. Dla $p\le r+1$ tracimy przy $\theta=0$ dodatkowo najwyżej $kL/q$ wskutek zmiany rozmiaru z $r$ na $r+1$. Pozostaje zapas $\epsilon/(3W)$.

Dla wszystkich tych rozmiarów w pasie (36.1) działa zatem (105.5) z $\Delta=r^{-\delta}$ jak w CXIX §2. Przedłużenie na czasy dodatnie używa tego samego argumentu z (77.2) oraz (89.2) co tam. Ograniczenie $p\le r$ służyło w tym kroku jedynie do porównania $C$ z $C_r$, już zastąpionego powyższą osłoną. Poza pasem korzystamy z (34.2) i zakresu $\theta\to1$ jak w CV §3, bo $q/(r+1)\to1$ i $s$ przy $r+1$ nadal jest rzędu $1/(TW)$. Wybór listy i odcięcia pozostaje związany z $r$. Nie zakładamy (143.1) przy $r+1$.

W konsekwencji dodatkowe karty dają błąd mniejszy od dowolnej odwrotnej potęgi $q$. Skok pełnej funkcji przywracamy jak w CXLIII §3. W potrzebnym zakresie $Z\le(\log q)^C$ pozostaje (38.6) z argumentem znaku odniesienia z CV §4. Dla dwóch końcowych poziomów z (38.7) stosujemy ten sam dowód co w XXXVIII §4, a następnie CXLII dla obu kandydatów i rozmiaru pomocniczego $p_*+1$. Wszystkie te poziomy mieszczą się w powyższym oknie po wyborze stałego $A$. To dowodzi wniosku.

**Zakres.** Wystarczyłby też bezpośrednio zapas $C_r(q_J)-P_r(q_J)>2r^{-\delta}$ z dopuszczalnym wykładnikiem CV, CXIX. Warunek (147.1) łatwiej odczytać z samych grup. Przy zbiegu progów argument o małej wariacji wszystkich kart zawodzi. Test nie rozstrzyga tego zakresu.
