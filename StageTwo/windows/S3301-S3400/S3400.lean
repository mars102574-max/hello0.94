import Direct300.Schedule

namespace Direct300.S3400

def slice : Slice := ⟨12197259858, 12200681032, 39575573031, 39587218042, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213824 := by decide +kernel

def plan : Schedule 12197259858 12200681032 39575573031 39587218042 :=
  .leaf slice bounds.1

end Direct300.S3400
