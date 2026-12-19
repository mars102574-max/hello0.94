import Direct300.Schedule

namespace Direct300.S5027

def slice : Slice := ⟨17712258997, 17715621220, 58521307995, 58532951946, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210139 := by decide +kernel

def plan : Schedule 17712258997 17715621220 58521307995 58532951946 :=
  .leaf slice bounds.1

end Direct300.S5027
