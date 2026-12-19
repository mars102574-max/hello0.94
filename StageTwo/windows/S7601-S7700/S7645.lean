import Direct300.Schedule

namespace Direct300.S7645

def slice : Slice := ⟨26429102338, 26432403843, 89005167542, 89016811489, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206345 := by decide +kernel

def plan : Schedule 26429102338 26432403843 89005167542 89016811489 :=
  .leaf slice bounds.1

end Direct300.S7645
