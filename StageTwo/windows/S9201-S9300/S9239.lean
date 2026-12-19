import Direct300.Schedule

namespace Direct300.S9239

def slice : Slice := ⟨31669682888, 31672957663, 107565622895, 107577266844, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204674 := by decide +kernel

def plan : Schedule 31669682888 31672957663 107565622895 107577266844 :=
  .leaf slice bounds.1

end Direct300.S9239
