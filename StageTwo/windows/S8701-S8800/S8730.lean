import Direct300.Schedule

namespace Direct300.S8730

def slice : Slice := ⟨30000814885, 30004097614, 101638852647, 101650496596, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205171 := by decide +kernel

def plan : Schedule 30000814885 30004097614 101638852647 101650496596 :=
  .leaf slice bounds.1

end Direct300.S8730
