import Direct300.Schedule

namespace Direct300.S3518

def slice : Slice := ⟨12600652472, 12604068450, 40949684143, 40961329154, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213499 := by decide +kernel

def plan : Schedule 12600652472 12604068450 40949684143 40961329154 :=
  .leaf slice bounds.1

end Direct300.S3518
