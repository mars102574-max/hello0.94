import Direct300.Schedule

namespace Direct300.S1482

def slice : Slice := ⟨5528124429, 5531677028, 17240444947, 17252089958, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222038 := by decide +kernel

def plan : Schedule 5528124429 5531677028 17240444947 17252089958 :=
  .leaf slice bounds.1

end Direct300.S1482
