import BinaryMM.Check
set_option Elab.async false
namespace BinaryMM.Check
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem piece0 : Covered ⟨222000000, 331000000, 222000000, 416500000, 222000000, 481000000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece1 : Covered ⟨222000000, 276500000, 416500000, 611000000, 222000000, 351500000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece2 : Covered ⟨222000000, 249250000, 416500000, 513750000, 351500000, 416250000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece3 : Covered ⟨222000000, 249250000, 416500000, 465125000, 416250000, 481000000⟩ :=
  .verified 9 (by decide +kernel)

theorem piece4 : Covered ⟨222000000, 235625000, 465125000, 489437500, 416250000, 448625000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece5 : Covered ⟨222000000, 228812500, 489437500, 513750000, 416250000, 432437500⟩ :=
  .verified 9 (by decide +kernel)

theorem piece6 : Covered ⟨222000000, 228812500, 489437500, 501593750, 432437500, 448625000⟩ :=
  .verified 6 (by decide +kernel)

theorem piece7 : Covered ⟨222000000, 225406250, 501593750, 507671875, 432437500, 440531250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece8 : Covered ⟨222000000, 223703125, 507671875, 513750000, 432437500, 436484375⟩ :=
  .verified 3 (by decide +kernel)

theorem piece9 : Covered ⟨222000000, 223703125, 507671875, 513750000, 436484375, 440531250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece10 : Covered ⟨223703125, 225406250, 507671875, 513750000, 432437500, 440531250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece11 : Covered ⟨222000000, 223703125, 501593750, 507671875, 440531250, 448625000⟩ :=
  .verified 3 (by decide +kernel)

theorem piece12 : Covered ⟨223703125, 225406250, 501593750, 507671875, 440531250, 448625000⟩ :=
  .verified 3 (by decide +kernel)

theorem piece13 : Covered ⟨222000000, 223703125, 507671875, 513750000, 440531250, 444578125⟩ :=
  .verified 3 (by decide +kernel)

theorem piece14 : Covered ⟨222000000, 223703125, 507671875, 513750000, 444578125, 448625000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece15 : Covered ⟨223703125, 225406250, 507671875, 513750000, 440531250, 444578125⟩ :=
  .verified 3 (by decide +kernel)

theorem piece16 : Covered ⟨223703125, 225406250, 507671875, 513750000, 444578125, 448625000⟩ :=
  .verified 3 (by decide +kernel)

theorem piece17 : Covered ⟨225406250, 228812500, 501593750, 513750000, 432437500, 440531250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece18 : Covered ⟨225406250, 228812500, 501593750, 507671875, 440531250, 448625000⟩ :=
  .verified 3 (by decide +kernel)

theorem piece19 : Covered ⟨225406250, 228812500, 507671875, 513750000, 440531250, 448625000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece20 : Covered ⟨228812500, 235625000, 489437500, 513750000, 416250000, 448625000⟩ :=
  .verified 8 (by decide +kernel)

theorem piece21 : Covered ⟨222000000, 228812500, 465125000, 477281250, 448625000, 464812500⟩ :=
  .verified 1 (by decide +kernel)

theorem piece22 : Covered ⟨222000000, 225406250, 477281250, 489437500, 448625000, 456718750⟩ :=
  .verified 4 (by decide +kernel)

theorem piece23 : Covered ⟨222000000, 225406250, 477281250, 489437500, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece24 : Covered ⟨225406250, 228812500, 477281250, 489437500, 448625000, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece25 : Covered ⟨222000000, 228812500, 465125000, 477281250, 464812500, 481000000⟩ :=
  .verified 5 (by decide +kernel)

theorem piece26 : Covered ⟨222000000, 225406250, 477281250, 489437500, 464812500, 472906250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece27 : Covered ⟨222000000, 225406250, 477281250, 489437500, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece28 : Covered ⟨225406250, 228812500, 477281250, 489437500, 464812500, 481000000⟩ :=
  .verified 5 (by decide +kernel)

theorem piece29 : Covered ⟨228812500, 235625000, 465125000, 489437500, 448625000, 481000000⟩ :=
  .verified 6 (by decide +kernel)

theorem piece30 : Covered ⟨222000000, 225406250, 489437500, 495515625, 448625000, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece31 : Covered ⟨222000000, 225406250, 495515625, 501593750, 448625000, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece32 : Covered ⟨222000000, 225406250, 489437500, 495515625, 456718750, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece33 : Covered ⟨222000000, 225406250, 495515625, 501593750, 456718750, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece34 : Covered ⟨225406250, 228812500, 489437500, 501593750, 448625000, 456718750⟩ :=
  .verified 4 (by decide +kernel)

theorem piece35 : Covered ⟨225406250, 228812500, 489437500, 501593750, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece36 : Covered ⟨222000000, 223703125, 501593750, 507671875, 448625000, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece37 : Covered ⟨223703125, 225406250, 501593750, 507671875, 448625000, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece38 : Covered ⟨222000000, 223703125, 507671875, 513750000, 448625000, 452671875⟩ :=
  .verified 4 (by decide +kernel)

theorem piece39 : Covered ⟨222000000, 223703125, 507671875, 513750000, 452671875, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece40 : Covered ⟨223703125, 225406250, 507671875, 513750000, 448625000, 456718750⟩ :=
  .verified 4 (by decide +kernel)

theorem piece41 : Covered ⟨222000000, 225406250, 501593750, 507671875, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece42 : Covered ⟨222000000, 223703125, 507671875, 513750000, 456718750, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece43 : Covered ⟨223703125, 225406250, 507671875, 513750000, 456718750, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece44 : Covered ⟨225406250, 228812500, 501593750, 507671875, 448625000, 456718750⟩ :=
  .verified 3 (by decide +kernel)

theorem piece45 : Covered ⟨225406250, 228812500, 507671875, 513750000, 448625000, 456718750⟩ :=
  .verified 4 (by decide +kernel)

theorem piece46 : Covered ⟨225406250, 228812500, 501593750, 507671875, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece47 : Covered ⟨225406250, 228812500, 507671875, 513750000, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece48 : Covered ⟨222000000, 225406250, 489437500, 495515625, 464812500, 472906250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece49 : Covered ⟨222000000, 223703125, 495515625, 501593750, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece50 : Covered ⟨223703125, 225406250, 495515625, 501593750, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece51 : Covered ⟨222000000, 225406250, 489437500, 495515625, 472906250, 481000000⟩ :=
  .verified 3 (by decide +kernel)

theorem piece52 : Covered ⟨222000000, 225406250, 495515625, 501593750, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece53 : Covered ⟨225406250, 228812500, 489437500, 495515625, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece54 : Covered ⟨225406250, 228812500, 495515625, 501593750, 464812500, 472906250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece55 : Covered ⟨225406250, 228812500, 489437500, 501593750, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece56 : Covered ⟨222000000, 223703125, 501593750, 507671875, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece57 : Covered ⟨223703125, 225406250, 501593750, 507671875, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece58 : Covered ⟨222000000, 223703125, 507671875, 513750000, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece59 : Covered ⟨223703125, 225406250, 507671875, 513750000, 464812500, 472906250⟩ :=
  .verified 3 (by decide +kernel)

theorem piece60 : Covered ⟨222000000, 225406250, 501593750, 507671875, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece61 : Covered ⟨222000000, 225406250, 507671875, 513750000, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece62 : Covered ⟨225406250, 228812500, 501593750, 507671875, 464812500, 472906250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece63 : Covered ⟨225406250, 228812500, 507671875, 513750000, 464812500, 472906250⟩ :=
  .verified 4 (by decide +kernel)

theorem piece64 : Covered ⟨225406250, 228812500, 501593750, 513750000, 472906250, 481000000⟩ :=
  .verified 4 (by decide +kernel)

theorem piece65 : Covered ⟨228812500, 235625000, 489437500, 501593750, 448625000, 464812500⟩ :=
  .verified 6 (by decide +kernel)

theorem piece66 : Covered ⟨228812500, 232218750, 501593750, 513750000, 448625000, 456718750⟩ :=
  .verified 4 (by decide +kernel)

theorem piece67 : Covered ⟨228812500, 232218750, 501593750, 507671875, 456718750, 464812500⟩ :=
  .verified 3 (by decide +kernel)

theorem piece68 : Covered ⟨228812500, 232218750, 507671875, 513750000, 456718750, 464812500⟩ :=
  .verified 4 (by decide +kernel)

theorem piece69 : Covered ⟨232218750, 235625000, 501593750, 513750000, 448625000, 464812500⟩ :=
  .verified 5 (by decide +kernel)

theorem piece70 : Covered ⟨228812500, 232218750, 489437500, 501593750, 464812500, 481000000⟩ :=
  .verified 5 (by decide +kernel)

theorem piece71 : Covered ⟨232218750, 235625000, 489437500, 501593750, 464812500, 481000000⟩ :=
  .verified 3 (by decide +kernel)

end BinaryMM.Check
