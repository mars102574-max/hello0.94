import Direct300.Schedule

namespace Direct300.S4889

def slice : Slice := ⟨17247988147, 17251354479, 56914442977, 56926086929, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210396 := by decide +kernel

def plan : Schedule 17247988147 17251354479 56914442977 56926086929 :=
  .leaf slice bounds.1

end Direct300.S4889
