import Direct300.Schedule

namespace Direct300.S8848

def slice : Slice := ⟨30388066195, 30391347036, 103012838677, 103024482627, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205053 := by decide +kernel

def plan : Schedule 30388066195 30391347036 103012838677 103024482627 :=
  .leaf slice bounds.1

end Direct300.S8848
