import Direct300.Schedule

namespace Direct300.S5016

def slice : Slice := ⟨17675272612, 17678635157, 58393224554, 58404868502, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210160 := by decide +kernel

def plan : Schedule 17675272612 17678635157 58393224554 58404868502 :=
  .leaf slice bounds.1

end Direct300.S5016
