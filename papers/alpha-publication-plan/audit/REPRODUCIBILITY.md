# Odtwarzalność

Odczytano plan, instrukcję i źródła tekstowe. Nie uruchamiano Lean, Lake, importów, CI ani programów certyfikacyjnych. Wykaz poleceń poza Lean powstanie przed odtworzeniem każdego certyfikatu. Pliki z Biblioteki nie są publikowane ani linkowane w tym repozytorium; wyniki kontroli wersji i sumy zostaną uzupełnione po identyfikacji właściwych plików.

## E02 · Pierwsze odtworzenie istniejącego skryptu (18 grudnia 2026)

Przypięte źródło: [check_alfa_c_228_232.js](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_c_228_232.js), obiekt `b410528d3f721ed57e383aeceb26bf1918e1dbdd`. Treść wykonana bez zmian, bez argumentów, w izolacie JavaScript V8 (wersja silnika niewystawiona); polecenie odtworzenia podane przez plik: `node check_alfa_c_228_232.js`.

```json
{
  "rows": 71,
  "signs": 138,
  "maximum": [
    18,
    17,
    16,
    16
  ],
  "distinct": 607927104783,
  "examples": 11,
  "formal": 540,
  "hermite": 675,
  "mellin": {
    "tests": 12,
    "worst": 0.0007319743630291864
  },
  "local": 2420
}
```

138 znaków i wykluczanie ułamków między końcami to obliczenia z arytmetyką całkowitą i przedziałami; wymagają odrębnej kontroli uzasadnienia osłon i redukcji do brzegu w C01. Kontrola Mellina i lokalnych siatek używa liczb zmiennoprzecinkowych i jest tylko diagnostyką. Wynik to odtworzenie tego samego skryptu, nie niezależna implementacja ani dowód asymptotyczny. E02 nadal IN PROGRESS.
