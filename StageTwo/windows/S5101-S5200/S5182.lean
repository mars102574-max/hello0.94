import Direct300.Schedule

namespace Direct300.S5182

def slice : Slice := ⟨18233057301, 18236415052, 60326120154, 60337764103, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209860 := by decide +kernel

def plan : Schedule 18233057301 18236415052 60326120154 60337764103 :=
  .leaf slice bounds.1

end Direct300.S5182
