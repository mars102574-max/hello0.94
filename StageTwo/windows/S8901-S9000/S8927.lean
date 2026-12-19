import Direct300.Schedule

namespace Direct300.S8927

def slice : Slice := ⟨30647203859, 30650483451, 103932710680, 103944354628, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204975 := by decide +kernel

def plan : Schedule 30647203859 30650483451 103932710680 103944354628 :=
  .leaf slice bounds.1

end Direct300.S8927
