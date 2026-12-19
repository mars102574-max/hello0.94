import Direct300.Schedule

namespace Direct300.S1754

def slice : Slice := ⟨6490595596, 6494120731, 20407887511, 20419532520, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220321 := by decide +kernel

def plan : Schedule 6490595596 6494120731 20407887511 20419532520 :=
  .leaf slice bounds.1

end Direct300.S1754
