import Direct300.Schedule

namespace Direct300.S1223

def slice : Slice := ⟨4604008216, 4607592639, 14224387505, 14236032517, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 224027 := by decide +kernel

def plan : Schedule 4604008216 4607592639 14224387505 14236032517 :=
  .leaf slice bounds.1

end Direct300.S1223
