import Direct300.Schedule

namespace Direct300.S4799

def slice : Slice := ⟨16944893703, 16948262782, 55866487532, 55878131480, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210568 := by decide +kernel

def plan : Schedule 16944893703 16948262782 55866487532 55878131480 :=
  .leaf slice bounds.1

end Direct300.S4799
