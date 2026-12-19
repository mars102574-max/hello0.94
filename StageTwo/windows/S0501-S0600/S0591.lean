import Direct300.Schedule

namespace Direct300.S0591

def slice : Slice := ⟨2306580354, 2310286164, 6872604552, 6884236523, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 231614 := by decide +kernel

def plan : Schedule 2306580354 2310286164 6872604552 6884236523 :=
  .leaf slice bounds.1

end Direct300.S0591
