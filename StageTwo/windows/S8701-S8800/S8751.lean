import Direct300.Schedule

namespace Direct300.S8751

def slice : Slice := ⟨30069748813, 30073031204, 101883375586, 101895019534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205150 := by decide +kernel

def plan : Schedule 30069748813 30073031204 101883375586 101895019534 :=
  .leaf slice bounds.1

end Direct300.S8751
