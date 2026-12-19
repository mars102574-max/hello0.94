import Direct300.Schedule

namespace Direct300.S8032

def slice : Slice := ⟨27705419784, 27708714278, 93511375963, 93523019910, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205906 := by decide +kernel

def plan : Schedule 27705419784 27708714278 93511375963 93523019910 :=
  .leaf slice bounds.1

end Direct300.S8032
