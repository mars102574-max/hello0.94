import Direct300.Schedule

namespace Direct300.S8089

def slice : Slice := ⟨27893177891, 27896471384, 94175081076, 94186725026, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205844 := by decide +kernel

def plan : Schedule 27893177891 27896471384 94175081076 94186725026 :=
  .leaf slice bounds.1

end Direct300.S8089
