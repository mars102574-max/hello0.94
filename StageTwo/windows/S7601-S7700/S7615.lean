import Direct300.Schedule

namespace Direct300.S7615

def slice : Slice := ⟨26330048501, 26333350566, 88655849059, 88667493007, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206380 := by decide +kernel

def plan : Schedule 26330048501 26333350566 88655849059 88667493007 :=
  .leaf slice bounds.1

end Direct300.S7615
