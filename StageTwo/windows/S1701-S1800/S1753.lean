import Direct300.Schedule

namespace Direct300.S1753

def slice : Slice := ⟨6487070369, 6490595596, 20396242502, 20407887511, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220327 := by decide +kernel

def plan : Schedule 6487070369 6490595596 20396242502 20407887511 :=
  .leaf slice bounds.1

end Direct300.S1753
