import Direct300.Schedule

namespace Direct300.S9095

def slice : Slice := ⟨31197956169, 31201233145, 105888894178, 105900538127, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204811 := by decide +kernel

def plan : Schedule 31197956169 31201233145 105888894178 105900538127 :=
  .leaf slice bounds.1

end Direct300.S9095
