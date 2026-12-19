import Direct300.Schedule

namespace Direct300.S9105

def slice : Slice := ⟨31230725236, 31234002058, 106005333673, 106016977622, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204802 := by decide +kernel

def plan : Schedule 31230725236 31234002058 106005333673 106016977622 :=
  .leaf slice bounds.1

end Direct300.S9105
