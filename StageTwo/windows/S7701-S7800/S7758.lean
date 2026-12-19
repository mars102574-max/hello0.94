import Direct300.Schedule

namespace Direct300.S7758

def slice : Slice := ⟨26802055337, 26805354757, 90320933824, 90332577775, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206214 := by decide +kernel

def plan : Schedule 26802055337 26805354757 90320933824 90332577775 :=
  .leaf slice bounds.1

end Direct300.S7758
