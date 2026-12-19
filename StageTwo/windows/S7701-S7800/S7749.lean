import Direct300.Schedule

namespace Direct300.S7749

def slice : Slice := ⟨26772359738, 26775659322, 90216138281, 90227782229, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206224 := by decide +kernel

def plan : Schedule 26772359738 26775659322 90216138281 90227782229 :=
  .leaf slice bounds.1

end Direct300.S7749
