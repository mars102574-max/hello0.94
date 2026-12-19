import Direct300.Schedule

namespace Direct300.S7616

def slice : Slice := ⟨26333350566, 26336652613, 88667493007, 88679136958, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206378 := by decide +kernel

def plan : Schedule 26333350566 26336652613 88667493007 88679136958 :=
  .leaf slice bounds.1

end Direct300.S7616
