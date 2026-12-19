import Direct300.Schedule

namespace Direct300.S7873

def slice : Slice := ⟨27181369144, 27184666473, 91659988007, 91671631953, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206084 := by decide +kernel

def plan : Schedule 27181369144 27184666473 91659988007 91671631953 :=
  .leaf slice bounds.1

end Direct300.S7873
