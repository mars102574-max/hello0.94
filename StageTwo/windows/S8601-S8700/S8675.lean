import Direct300.Schedule

namespace Direct300.S8675

def slice : Slice := ⟨29820239913, 29823523531, 100998435431, 101010079378, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205227 := by decide +kernel

def plan : Schedule 29820239913 29823523531 100998435431 101010079378 :=
  .leaf slice bounds.1

end Direct300.S8675
