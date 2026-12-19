import Direct300.Schedule

namespace Direct300.S8786

def slice : Slice := ⟨30184622948, 30187904777, 102290913815, 102302557762, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205115 := by decide +kernel

def plan : Schedule 30184622948 30187904777 102290913815 102302557762 :=
  .leaf slice bounds.1

end Direct300.S8786
