import Direct300.Schedule

namespace Direct300.S9094

def slice : Slice := ⟨31194679178, 31197956169, 105877250231, 105888894178, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204812 := by decide +kernel

def plan : Schedule 31194679178 31197956169 105877250231 105888894178 :=
  .leaf slice bounds.1

end Direct300.S9094
