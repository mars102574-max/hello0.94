import Direct300.Schedule

namespace Direct300.S1489

def slice : Slice := ⟨5552990296, 5556542121, 17321960014, 17333605024, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221990 := by decide +kernel

def plan : Schedule 5552990296 5556542121 17321960014 17333605024 :=
  .leaf slice bounds.1

end Direct300.S1489
